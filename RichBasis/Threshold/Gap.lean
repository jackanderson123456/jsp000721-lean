import RichBasis.Threshold.Reject

/-!
# A gap in the sizes of the summands

For h fresh possible positions with at least one above the last scale,
two consecutive scales give the same set of large positions. Rounding
at the lower scale loses at most 2h in the sum of the quotients.
-/

namespace RichBasis.Threshold

open Finset ComplexConjugate
noncomputable section

open scoped Classical

variable {h : ℕ} {I : Type*} [DecidableEq I]

theorem stable_pair (b : ℕ → Finset (Fin h)) (dec : ∀ i, b (i+1) ⊆ b i)
    (ne : (b h).Nonempty) : ∃ i : Fin h, b i.val = b (i.val+1) := by
  by_contra! e
  have bound (i : ℕ) (hi : i ≤ h) : (b i).card+i ≤ h := by
    induction i with
    | zero => simpa using card_le_univ (b 0)
    | succ i ih =>
      have l := ih (by omega)
      have s : b (i+1) ⊂ b i := Finset.ssubset_iff_subset_ne.mpr ⟨dec i,Ne.symm (e ⟨i,hi⟩)⟩
      have c := card_lt_card s
      omega
  have := bound h le_rfl
  have := card_pos.mpr ne
  omega

theorem rounded (x : Fin h → ℕ) (r s : Finset (Fin h)) (sub : s ⊆ r)
    (Q : ℕ) (pq : 0 < Q) (low : ∀ i ∈ r, i ∉ s → x i ≤ Q) :
    ∃ u : Fin (2*h+1),
      (∑ i ∈ r, x i) / Q - u.val = ∑ i ∈ s, x i / Q := by
  let e := ∑ i ∈ s, x i / Q
  let b := ∑ i ∈ s, x i % Q
  let d := ∑ i ∈ r \ s, x i
  have lr : b ≤ h*Q := by
    have u := sum_le_card_nsmul s (fun i => x i%Q) Q
      (fun i _ => (Nat.mod_lt _ pq).le)
    rw [smul_eq_mul] at u
    exact u.trans (Nat.mul_le_mul_right _ (by simpa using card_le_univ s))
  have ld : d ≤ h*Q := by
    have u := sum_le_card_nsmul (r \ s) x Q (fun i hi =>
      low i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2)
    rw [smul_eq_mul] at u
    exact u.trans (Nat.mul_le_mul_right _ (by simpa using card_le_univ (r \ s)))
  have form : ∑ i ∈ r, x i = d + (b + e*Q) := by
    rw [← sum_sdiff sub]
    unfold d b e
    rw [sum_mul,← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun i _ => by rw [Nat.mul_comm (x i/Q),Nat.mod_add_div]
  have l : e ≤ (∑ i ∈ r, x i) / Q := by
    rw [Nat.le_div_iff_mul_le pq,form]
    omega
  have u : (∑ i ∈ r, x i) / Q < e + 2*h+1 := by
    rw [Nat.div_lt_iff_lt_mul pq,Nat.add_mul,one_mul,Nat.add_mul,
      Nat.mul_assoc 2 h Q,form]
    omega
  exact ⟨⟨(∑ i ∈ r, x i) / Q - e,by omega⟩,by change _ / Q - (_ / Q - e) = e; omega⟩

def restSet (x : Tuple h) (z : ℕ) := (univ : Finset (Fin h)).filter fun i => x i ≠ z
def highSet (x : Tuple h) (z Q : ℕ) := (restSet x z).filter fun i => Q < x i

theorem size_gap {x : Tuple h} {z : ℕ} (q : ℕ → ℕ) (mono : Monotone q)
    (large : h * q h < ∑ i ∈ restSet x z, x i) :
    ∃ i : Fin h, highSet x z (q i.val) = highSet x z (q (i.val+1)) ∧
      (highSet x z (q i.val)).Nonempty := by
  have ne : (highSet x z (q h)).Nonempty := by
    by_contra! e
    have k (i) (hi : i ∈ restSet x z) : x i ≤ q h := by
      by_contra! hm
      have t : i ∈ highSet x z (q h) := mem_filter.mpr ⟨hi,hm⟩
      rw [e] at t
      exact notMem_empty _ t
    have u := sum_le_card_nsmul (restSet x z) x (q h) k
    rw [smul_eq_mul] at u
    exact not_le_of_gt large (u.trans
      (Nat.mul_le_mul_right _ (by simpa using card_le_univ (restSet x z))))
  have dec {a b : ℕ} (e : a ≤ b) : highSet x z (q b) ⊆ highSet x z (q a) := by
    intro i hi
    obtain ⟨r,l⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨r,lt_of_le_of_lt (mono e) l⟩
  obtain ⟨i,r⟩ := stable_pair (fun j => highSet x z (q j)) (fun j => dec (Nat.le_succ _)) ne
  exact ⟨i,r,ne.mono (dec i.isLt.le)⟩

end
end RichBasis.Threshold
