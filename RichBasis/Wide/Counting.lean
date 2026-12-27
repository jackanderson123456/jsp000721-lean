import RichBasis.Wide.Gaps

/-!
# Multiplying counts across different first summands

A family is indexed by its first summand and m-1 independent
choices. Labels distinguish every position, so there is no
factorial loss when passing to unordered sets.
-/

namespace RichBasis.Wide

open Finset Filter Powers
noncomputable section
variable {m : ℕ}

variable {A : Set ℕ} {n a q b M T t : ℕ}

def Family (A : Set ℕ) (m n q a : ℕ) : Prop :=
  ∃ F : (Fin (m-1) → Fin q) → Finset ℕ, Function.Injective F ∧
    ∀ g, F g ∈ reps A (m+1) n ∧ a ∈ F g ∧ ∀ x ∈ F g, tag m x = tag m a → x = a

theorem combine (f : Fin t → ℕ) (inj : Function.Injective f) (z : Label m)
    (hz : ∀ i, tag m (f i) = z) (h : ∀ i, Family A m n q (f i)) :
    t*q^(m-1) ≤ (reps A (m+1) n).card := by
  classical
  choose F hi hf using h
  let G := fun j : Fin t × (Fin (m-1) → Fin q) => F j.1 j.2
  have gi : Function.Injective G := by
    rintro ⟨i,g⟩ ⟨j,k⟩ e
    change F i g = F j k at e
    have t := (hf i g).2.1
    rw [e] at t
    have eq := inj ((hf j k).2.2 _ t ((hz i).trans (hz j).symm))
    subst j
    rw [hi _ e]
  have le := card_le_card_of_injOn (s := univ) (t := reps A (m+1) n)
    G (fun j _ => (hf _ _).1) gi.injOn
  simpa [Fintype.card_fun] using le

theorem count_slots (hm : 2 ≤ m) (r : Fin m → Label m) (p : Fin m)
    (ha : a ∈ A) (le : a ≤ n) (inj : Function.Injective r)
    (sep : ∀ j, r j ≠ tag m a) (total : ∑ j, r j = stamp m m (n-a))
    {θ t₀ ε : ℝ} (h : Dense m M θ ε) (many : M*q ≤ T)
    (free : ∀ j, j ≠ p → ∀ x, b < x → x ≤ b+T → tag m x = r j →
      Near (turn m) (wave θ x) t₀ ε → x ∈ A)
    (pivot : ∀ y, (m-1)*(b+1) ≤ y → y ≤ (m-1)*(b+T) →
      Near (turn m) (wave θ y) ((m-1:ℕ)*t₀) ((m-1:ℕ)*ε) →
      y ≤ n-a ∧ (tag m (n-a-y) = r p → n-a-y ∈ A)) :
    Family A m n q a := by
  classical
  have k : #(univ.erase p) = m-1 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  let u := (equivFinOfCardEq k).symm
  let j := fun l : Fin (m-1) => (u l).val
  have avoid (l : Fin (m-1)) : j l ≠ p := (mem_erase.mp (u l).property).1
  choose f fi hf using fun l => h.many many (r (j l)) b t₀
  have lab (l v) : tag m (f l v) = r (j l) := (hf l v).2.2.1
  have hinj (l v l' v') (e : f l v = f l' v') : l = l' ∧ v = v' := by
    have te := congrArg (tag m) e
    rw [lab,lab] at te
    have eq : l = l' := u.injective (Subtype.ext (inj te))
    subst l'
    exact ⟨rfl,fi _ e⟩
  let V := fun g : Fin (m-1) → Fin q => fun l => f l (g l)
  let c := fun g => n-a-∑ l, V g l
  have fill (g) : c g ∈ A ∧ tag m (c g) = r p ∧ (∑ l, V g l) + c g + a = n := by
    have low : (m-1)*(b+1) ≤ ∑ l, V g l := by
      simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
        sum_le_sum (s := univ) fun l _ => (show b+1 ≤ f l (g l) from (hf l (g l)).1)
    have high : (∑ l, V g l) ≤ (m-1)*(b+T) := by
      simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
        sum_le_sum (s := univ) fun l _ => (hf l (g l)).2.1
    have phase := Near.sum_const univ (f := fun l => wave θ (V g l)) t₀ ε
      (fun l _ => (hf l (g l)).2.2.2)
    rw [card_univ,Fintype.card_fin,← wave_sum] at phase
    obtain ⟨le',ok⟩ := pivot _ low high phase
    have tc : tag m (c g) = r p := pivot_tag hm p u total (V g) (fun l => lab l _) le'
    exact ⟨ok tc,tc,by unfold c; omega⟩
  let F := fun g => insert a (insert (c g) (univ.image (V g)))
  have labv (g l) : tag m (V g l) = r (j l) := lab _ _
  have an (g l) : V g l ≠ a := fun e =>
    sep _ ((labv g l).symm.trans (congrArg _ e))
  have cn (g l g') : V g l ≠ c g' := fun e => avoid l
    (inj ((labv g l).symm.trans ((congrArg _ e).trans (fill g').2.1)))
  refine ⟨F,?_,?_⟩
  · intro g g' e
    funext l
    have mem : V g l ∈ F g' := by
      rw [← e]
      exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ (mem_univ _)))
    simp only [F,mem_insert,mem_image] at mem
    rcases mem with h'|h'|⟨k,_,h'⟩
    · exact (an g l h').elim
    · exact (cn g l g' h').elim
    · obtain ⟨rfl,hk⟩ := hinj _ _ _ _ h'
      exact hk.symm
  intro g
  obtain ⟨ca,tc,eq⟩ := fill g
  have vc : c g ∉ univ.image (V g) := by
    rintro h'
    obtain ⟨l,_,e⟩ := mem_image.mp h'
    exact cn g l g e
  have va : a ∉ insert (c g) (univ.image (V g)) := by
    simp only [mem_insert,mem_image]
    rintro (e|⟨l,_,e⟩)
    · exact sep _ (tc.symm.trans (congrArg _ e.symm))
    · exact an g l e
  have vi : Function.Injective (V g) := fun _ _ e => (hinj _ _ _ _ e).1
  refine ⟨mem_reps.mpr ⟨?_,?_,?_⟩,mem_insert_self _ _,?_⟩
  · unfold F
    rw [card_insert_of_notMem va,card_insert_of_notMem vc,card_image_of_injective _ vi,
      card_univ,Fintype.card_fin]; omega
  · intro x hx
    simp only [F,mem_insert,mem_image] at hx
    rcases hx with rfl|rfl|⟨l,_,rfl⟩
    · exact ha
    · exact ca
    · exact free _ (avoid l) _ (hf l _).1 (hf l _).2.1 (labv g l) (hf l _).2.2.2
  · unfold F
    rw [sum_insert va,sum_insert vc,sum_image vi.injOn]; omega
  · intro x hx e
    simp only [F,mem_insert,mem_image] at hx
    rcases hx with rfl|rfl|⟨l,_,rfl⟩
    · rfl
    · exact (sep p (tc.symm.trans e)).elim
    · exact (sep _ ((labv g l).symm.trans e)).elim

end
end RichBasis.Wide
