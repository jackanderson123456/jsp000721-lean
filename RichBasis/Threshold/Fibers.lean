import RichBasis.Threshold.Multiplier

/-!
# Two free positions

For a fixed tuple sum and one nontrivial linear statistic of quotients,
all but two positions and one remainder determine the tuple.
-/

namespace RichBasis.Threshold

open Finset ComplexConjugate
noncomputable section

open scoped Classical

abbrev Tuple (h : ℕ) := Fin h → ℕ

variable {h n Q : ℕ}

/-- A family of ordered representations, with the common sum recorded. -/
def Sums (s : Finset (Tuple h)) (n : ℕ) := ∀ x ∈ s, ∑ i, x i = n

theorem Sums.bound {s : Finset (Tuple h)} (hs : Sums s n) {x : Tuple h}
    (hx : x ∈ s) (i : Fin h) : x i ≤ n := by
  rw [← hs x hx]
  exact single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem Sums.subset {s t : Finset (Tuple h)} (hs : Sums s n)
    (ht : t ⊆ s) : Sums t n := fun x hx => hs x (ht hx)

theorem recover_entry {x y : Tuple h} {i : Fin h} (he : ∑ j, x j = ∑ j, y j)
    (rest : ∀ j ≠ i, x j = y j) : x = y := by
  have h : ∑ j ∈ univ.erase i, x j = ∑ j ∈ univ.erase i, y j :=
    sum_congr rfl fun j hj => rest j (mem_erase.mp hj).1
  rw [← add_sum_erase univ x (mem_univ i),← add_sum_erase univ y (mem_univ i),h] at he
  funext j
  by_cases e : j = i
  · subst j; omega
  · exact rest j e

theorem two_free {s : Finset (Tuple h)} (hs : Sums s n)
    (i j : Fin h) (ne : i ≠ j) (code : Tuple h → ℕ) (bound : ∀ x ∈ s, code x < Q)
    (recover : ∀ x ∈ s, ∀ y ∈ s, code x = code y →
      (∀ k, k ≠ i → k ≠ j → x k = y k) → x i = y i) :
    s.card ≤ Q * (n+1)^(h-2) := by
  let slot (k : Fin h) := if k = i then range Q else if k = j then {0} else range (n+1)
  let enc (x : Tuple h) (k : Fin h) := if k = i then code x else if k = j then 0 else x k
  have inj : Set.InjOn enc ↑s := by
    intro x hx y hy e
    have r : ∀ k, k ≠ i → k ≠ j → x k = y k := by
      intro k u v
      simpa only [enc,if_neg u,if_neg v] using congrFun e k
    have c : code x = code y := by simpa [enc] using congrFun e i
    apply recover_entry ((hs x hx).trans (hs y hy).symm) (i := j)
    intro k hk
    by_cases h' : k = i
    · subst k; exact recover x hx y hy c r
    · exact r k h' hk
  have maps : Set.MapsTo enc ↑s ↑(Fintype.piFinset slot) := by
    intro x hx
    apply Fintype.mem_piFinset.mpr
    intro k
    unfold enc slot
    split_ifs
    · exact mem_range.mpr (bound x hx)
    · exact mem_singleton.mpr rfl
    · exact mem_range.mpr (Nat.lt_succ_of_le (hs.bound hx _))
  apply (card_le_card_of_injOn enc maps inj).trans
  rw [Fintype.card_piFinset]
  let g (k : Fin h) := (slot k).card
  have hj : j ∈ (univ : Finset (Fin h)).erase i := mem_erase.mpr ⟨Ne.symm ne,mem_univ _⟩
  change ∏ k, g k ≤ _
  rw [← mul_prod_erase univ g (mem_univ i),← mul_prod_erase _ g hj]
  have hi : g i = Q := by simp [g,slot]
  have hj' : g j = 1 := by simp [g,slot,Ne.symm ne]
  have hr : ∏ k ∈ (univ.erase i).erase j, g k = (n+1)^(h-2) := by
    calc
      _ = ∏ _k ∈ (univ.erase i).erase j, (n+1) := by
        apply prod_congr rfl
        intro k hk
        simp [g,slot,(mem_erase.mp hk).1,(mem_erase.mp (mem_erase.mp hk).2).1]
      _ = _ := by
        rw [prod_const,card_erase_of_mem hj,card_erase_of_mem (mem_univ _),
          card_univ,Fintype.card_fin,Nat.sub_sub]
  rw [hi,hj',hr,one_mul]

/-- Integral affine statistic for a guard on a wide or a narrow band. -/
structure Test where
  scale : ℕ
  count : ℕ
  target : ℤ
  pos : 0 < scale
  nonzero : 0 < count

def Test.atValue (T : Test) (x : ℕ) : ℤ :=
  (T.count:ℤ) * (x/T.scale:ℕ) - T.target

def Test.stat (T : Test) (x : Tuple h) (i : Fin h) := T.atValue (x i)

theorem Test.recover (T : Test) {a b : ℕ} (eq : T.atValue a = T.atValue b)
    (rem : a%T.scale = b%T.scale) : a = b := by
  unfold atValue at eq
  have nz : (T.count:ℤ) ≠ 0 := by exact_mod_cast T.nonzero.ne'
  have hd := mul_left_cancel₀ nz (sub_left_inj.mp eq)
  have u : a/T.scale = b/T.scale := by exact_mod_cast hd
  have e := Nat.mod_add_div a T.scale
  rw [rem,u,Nat.mod_add_div] at e
  exact e.symm

theorem Test.fiber_bound (T : Test) {s : Finset (Tuple h)}
    (hs : Sums s n) {J : Finset (Fin h)} {j : Fin h} (hj : j ∉ J)
    {L : ℕ} {e : Tuple h × Tuple h} (he : e ∈ probes J L) (v : ℤ) :
    (s.filter fun x => difference T.stat e.1 e.2 x = v).card ≤
      T.scale * (n+1)^(h-2) := by
  obtain ⟨hg,hne⟩ := mem_filter.mp he
  obtain ⟨hf₁,hf₂⟩ := mem_product.mp hg
  have az := (mem_words.mp hf₁).2 j hj
  have bz := (mem_words.mp hf₂).2 j hj
  obtain ⟨i,ei⟩ : ∃ i, e.1 i ≠ e.2 i := by
    by_contra! h'
    exact hne (funext h')
  have ne : i ≠ j := by rintro rfl; omega
  let d (k : Fin h) := (e.1 k:ℤ) - e.2 k
  have dz : d j = 0 := by simp [d,az,bz]
  have dn : d i ≠ 0 := by unfold d; omega
  have form (x : Tuple h) :
      difference T.stat e.1 e.2 x = ∑ k, d k * T.atValue (x k) := by
    simp only [difference,tone,d,Test.stat,sub_mul,sum_sub_distrib]
  refine two_free (hs.subset (filter_subset _ _)) i j ne
    (fun x => x i % T.scale) (fun _ _ => Nat.mod_lt _ T.pos) ?_
  intro x hx y hy same rest
  have eq := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  rw [form,form,← add_sum_erase univ _ (mem_univ i),← add_sum_erase univ
    (fun k => d k * T.atValue (y k)) (mem_univ i)] at eq
  have r : ∑ k ∈ univ.erase i, d k * T.atValue (x k) =
      ∑ k ∈ univ.erase i, d k * T.atValue (y k) := by
    apply sum_congr rfl
    intro k hk
    by_cases hj' : k = j
    · subst k; rw [dz,zero_mul,zero_mul]
    · rw [rest k (mem_erase.mp hk).1 hj']
  rw [r] at eq
  exact T.recover (mul_left_cancel₀ dn (add_right_cancel eq)) same

end
end RichBasis.Threshold
