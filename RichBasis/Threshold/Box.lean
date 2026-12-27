import RichBasis.Threshold.Mass

/-!
# A quantitative box criterion from finitely many small coefficients
-/

namespace RichBasis.Threshold

open Finset ComplexConjugate
noncomputable section

open scoped Classical

variable {I X : Type*} [Fintype I] [DecidableEq I]
  {s : Finset X} {z : X → I → ℂ} {J : Finset I} {L : ℕ} {σ : ℝ}

theorem inside_mass (hl : 1 ≤ L) (unit : ∀ x, ∀ i, ‖z x i‖ = 1) (pos : 0 < σ) :
    mass s z J L ≤ ((s.filter fun x => box J σ (z x)).card : ℝ) *
      budget (Fintype.card I) L + (2/σ)^2 * ∑ i ∈ J, mass s z (J.erase i) L := by
  have e := sum_le_sum (s := s) fun x _ => pointwise_bound hl J (unit x) pos
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,← mul_sum,sum_comm] at e
  exact e

theorem boundary_cost (hl : 1 ≤ L) (unit : ∀ x, ∀ i, ‖z x i‖ = 1)
    (mix : mixed s z J L) (large : 8 * (2/σ)^2 * Fintype.card I ≤ (L:ℝ)) :
    (2/σ)^2 * ∑ i ∈ J, mass s z (J.erase i) L ≤ ((L:ℝ)^J.card * s.card)/4 := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L from hl)
  apply le_of_mul_le_mul_left _ hp
  rw [mul_left_comm, mul_sum]
  calc
    _ ≤ (2/σ)^2 * ∑ _i ∈ J, 2 * ((L:ℝ)^J.card * s.card) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply sum_le_sum
      intro i hi
      have h := (mass_bounds hl unit mix (erase_subset i J)).2
      have e : (L:ℝ)^(J.erase i).card * L = (L:ℝ)^J.card := by
        rw [← pow_succ,card_erase_add_one hi]
      exact (mul_le_mul_of_nonneg_left h hp.le).trans (le_of_eq (by rw [← e]; ring))
    _ = (8 * (2/σ)^2 * J.card) * (((L:ℝ)^J.card * s.card)/4) := by
      rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (card_le_univ J)) (by positivity)).trans large

theorem box_count (hl : 1 ≤ L) (unit : ∀ x, ∀ i, ‖z x i‖ = 1)
    (mix : mixed s z J L) (pos : 0 < σ)
    (large : 8 * (2/σ)^2 * Fintype.card I ≤ (L:ℝ)) :
    (s.card:ℝ) ≤ 4 * budget (Fintype.card I) L *
      ((s.filter fun x => box J σ (z x)).card : ℝ) := by
  have lo := (mass_bounds hl unit mix (Finset.Subset.refl J)).1
  have hi := inside_mass (s := s) (J := J) hl unit pos
  have cost := boundary_cost hl unit mix large
  have b : (s.card:ℝ) ≤ (L:ℝ)^J.card * s.card :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by exact_mod_cast hl))
  linarith only [lo,hi,cost,b]

end
end RichBasis.Threshold
