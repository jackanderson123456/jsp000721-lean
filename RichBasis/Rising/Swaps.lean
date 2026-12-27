import RichBasis.Rising.Translations

/-!
# Deletion using many pairs and a block at the current scale
-/

namespace RichBasis.Rising

open Finset Filter Powers
open Wide hiding World Layout Plan Block
open Wide.Size
open scoped Classical
noncomputable section
variable {m : ℕ}


namespace Layout

variable {T : Layout m} {x n : ℕ} {B : Set ℕ} {D : Prop}

variable {p q : ℕ} {u : Key m}

def Spare (T : Layout m) (B : Set ℕ) (p : ℕ) : Prop :=
  ∀ u : Key m, High u → u ≠ pinKey m → ∀ q, T.heavy u q →
    ∃ U : Finset ℕ, 2*(m+1) < #U ∧ ∀ q' ∈ U,
      q' ∈ B ∧ ∃ p' ∈ B, p+q = p'+q' ∧ p' ≠ q'

private theorem fresh_pair {f : Fin (m+1) → ℕ} {U : Finset ℕ}
    (big : 2*(m+1) < #U)
    (pair : ∀ q' ∈ U, q' ∈ B ∧ ∃ p' ∈ B, p+q = p'+q' ∧ p' ≠ q') :
    ∃ p' ∈ B, ∃ q' ∈ B, p+q = p'+q' ∧ p' ≠ q' ∧
      (∀ i, f i ≠ p') ∧ (∀ i, f i ≠ q') := by
  let F := univ.image f
  let G := univ.image (fun i => p+q-f i)
  have a : #F ≤ m+1 := card_image_le.trans (by simp)
  have b : #G ≤ m+1 := card_image_le.trans (by simp)
  obtain ⟨v,hv,nv⟩ := exists_mem_notMem_of_card_lt_card
    (show #(F ∪ G) < #U from (card_union_le _ _).trans_lt (by omega))
  obtain ⟨vB,w,wB,e,ne⟩ := pair v hv
  refine ⟨w,wB,v,vB,e,ne,fun i hi => nv (mem_union_right _ ?_),
    fun i hi => nv (mem_union_left _ ?_)⟩
  · exact mem_image.mpr ⟨i,mem_univ _,by omega⟩
  · exact mem_image.mpr ⟨i,mem_univ _,hi⟩

def hits (p : ℕ) (f : Fin (m+1) → ℕ) := univ.filter fun i => f i = p

def Fewest (D : Prop) (B : Set ℕ) (p n : ℕ) (f : Fin (m+1) → ℕ) :=
  ∀ g : Fin (m+1) → ℕ, Gives D B univ g n → #(hits p f) ≤ #(hits p g)

theorem Stuck.minimize (s : T.Stuck D B p n) :
    ∃ f : Fin (m+1) → ℕ, Gives D B univ f n ∧ Fewest D B p n f := by
  classical
  let P (k : ℕ) := ∃ f : Fin (m+1) → ℕ, Gives D B univ f n ∧ #(hits p f) = k
  obtain ⟨f,hf⟩ := s.old
  have ex : ∃ k, P k := ⟨_,f,hf,rfl⟩
  obtain ⟨g,hg,e⟩ := Nat.find_spec ex
  exact ⟨g,hg,fun a ha => e.le.trans (Nat.find_min' ex (show P #(hits p a) from ⟨a,ha,rfl⟩))⟩

theorem Stuck.no_large (s : T.Stuck D B p n) (sp : T.Spare B p)
    {f : Fin (m+1) → ℕ} (h : Gives D B univ f n) (few : Fewest D B p n f)
    (hu : High u) (ne : u ≠ pinKey m) {j : Fin (m+1)}
    (t : T.Hit (.inr (.inl u)) (f j)) : False := by
  obtain ⟨i,hi⟩ := s.must h
  have ij : i ≠ j := by
    rintro rfl
    have tag' : tag m (f i) = post u := t.shape.2
    rw [hi,s.hp] at tag'
    have g := private_key (core_red m) (clean_private (clean_red m) u.2)
      (s := .inl (pinKey m)) (core_red m) (congrArg (Powers.red m + ·) tag')
    exact ne g.symm
  obtain ⟨U,hU,pair⟩ := sp u hu ne _ (t.loc.1 hu)
  obtain ⟨a,ha,b,hb,eq,ab,na,nb⟩ := fresh_pair (f := f) hU pair
  have ma : a ≠ p := fun e => na i (hi.trans e.symm)
  have mb : b ≠ p := fun e => nb i (hi.trans e.symm)
  have ji : j ∈ univ.erase i := mem_erase.mpr ⟨ij.symm,mem_univ _⟩
  have h1 := h.remove i (mem_univ i)
  have h2 := h1.remove j ji
  have h4 := h2.replace ji hb (fun _ l _ => nb l)
  have h5 := h4.replace (mem_univ i) ha (by
    intro _ l _
    dsimp
    split
    · exact ab.symm
    · exact na l)
  have le : f i ≤ n := by
    rw [← h.2.1]; exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)
  have le' : f j ≤ n-f i := by
    rw [← h1.2.1]; exact single_le_sum (fun _ _ => Nat.zero_le _) ji
  rw [show n - f i - f j + b + a = n by omega] at h5
  let g := fun l => if l = i then a else if l = j then b else f l
  have lt : hits p g ⊂ hits p f := by
    constructor
    · intro l hl
      apply mem_filter.mpr
      obtain ⟨u',v⟩ := mem_filter.mp hl
      refine ⟨u',?_⟩
      unfold g at v
      split at v
      · exact (ma v).elim
      split at v
      · exact (mb v).elim
      exact v
    · intro sub
      have a' := (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ i,hi⟩))).2
      exact ma (by simpa [g] using a')
  exact (not_lt_of_ge (few g h5)) (card_lt_card lt)

theorem Stuck.high (s : T.Stuck D B p n) (sp : T.Spare B p)
    {X : Label m} (c : Core X) (e : stamp m (m+1) n = X + post u) : High u := by
  obtain ⟨f,h,few⟩ := s.minimize
  obtain ⟨i,hi⟩ := s.must h
  choose w ev using fun j => s.hb _ (h.1 j (mem_univ _))
  let g := fun j => (tag m (f j)).1.2.val
  have small (j) : g j ≤ 3 := by
    have a := ev j
    rcases hw : w j with l|v|⟨v,k⟩ <;> rw [hw] at a
    · dsimp [g]
      rw [a.shape.1]
      exact Nat.zero_le 3
    · have b : g j = level v := by unfold g; rw [a.shape.2]; rfl
      rw [b]
      by_cases t : High v
      · by_cases eq : v = pinKey m
        · rw [eq,pin_level]
        exact (s.no_large sp h few t eq a).elim
      exact le_of_not_ge t
    · have b : g j = level (grid (.inr (v,k))) := by unfold g; rw [a.shape.2]; rfl
      rw [b]
      exact le_of_not_ge (strip_low a.loc.1 k)
  have lo : 3 ≤ ∑ j, g j := by
    have b : g i = 3 := by dsimp [g]; rw [hi,s.hp]; exact pin_level m
    exact b.ge.trans (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))
  have up := sum_le_sum (s := univ) fun j _ => small j
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at up
  have t : ∑ j, (tag m (f j)).1.2 = u.1.2 := by
    have k := h.read m
    rw [card_univ,Fintype.card_fin,e] at k
    have a := congrArg Prod.fst k
    rw [Prod.fst_sum,Prod.fst_add,c.1,zero_add] at a
    rw [← Prod.snd_sum,a]
    rfl
  have r : ((∑ j, g j : ℕ) : ZMod (4*m+9)) = u.1.2 := by
    simpa only [g,Nat.cast_sum,ZMod.natCast_zmod_val] using t
  rw [High,level,← r,ZMod.val_natCast_of_lt (by omega)]
  exact lo

/-- A failure of deletion forces the pin test label, not just a high key. -/
theorem Stuck.label (hm : 2 ≤ m) (s : T.Stuck D B p n) (sp : T.Spare B p)
    {L : ℕ} (basis : From D B (m+1) L)
    (avail : ∀ v : Key m, High v → ∃ x, T.Ready B p v x n ∧ L+x ≤ n) :
    stamp m (m+1) n = Powers.red m + post (pinKey m) := by
  obtain ⟨v,hv⟩ := choose_key (stamp m (m+1) n)
  let X := stamp m (m+1) n - post v
  have c : Core X := hv (.inl v) rfl
  have e : stamp m (m+1) n = X + post v := (sub_add_cancel _ _).symm
  obtain ⟨z,rz,hz⟩ := avail v (s.high sp c e)
  obtain ⟨eq,ex,_⟩ := s.sealed hm c e rz basis hz
  exact e.trans (congrArg₂ (· + ·) ex (congrArg post eq))

/-- A uniform sufficient condition for removal of a particular pin. -/
theorem removable (hm : 2 ≤ m) (hb : T.In B) (w : Works D B (m+1))
    (hp : tag m p = post (pinKey m)) (sp : T.Spare B p)
    (avail : ∀ L : ℕ, ∀ᶠ n : ℕ in atTop, ∀ v : Key m, High v → ∃ x, T.Ready B p v x n ∧ L+x ≤ n)
    (escape : ∀ L : ℕ, ∀ᶠ n : ℕ in atTop, T.Red (n-p) →
      ∃ x, T.Ready B p (pinKey m) x n ∧ L+x ≤ n ∧ ¬ T.Sealed (n-x)) :
    Works D (B \ {p}) (m+1) := by
  classical
  obtain ⟨L,hL⟩ := eventually_atTop.mp w
  apply ((escape L).and ((avail L).and (eventually_ge_atTop L))).mono
  rintro n ⟨hn,ready,large⟩
  by_contra fail
  have s : T.Stuck D B p n := ⟨hb,hp,hL _ large,fail⟩
  have e := s.label hm sp hL ready
  obtain ⟨z,hz,le,no⟩ := hn (s.red hm e)
  exact no (s.sealed hm (core_red m) e hz hL le).2.2

end Layout

end
end RichBasis.Rising
