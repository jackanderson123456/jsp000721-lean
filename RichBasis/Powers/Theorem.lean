import RichBasis.Powers.CountAll
import RichBasis.Powers.TestCount
import RichBasis.Threshold.Boundary

/-!
# Exact answer for power lower bounds at every order h ≥ 3

The positive coefficient is universally quantified in `PowerForces`.
At the endpoint we give a single positive coefficient for each h,
leaving open the effect of increasing that coefficient.
-/

namespace RichBasis

open Filter

namespace Powers

noncomputable def constant (m : ℕ) : ℝ := ((price m : ℝ)^(m-1))⁻¹

theorem constant_pos (m : ℕ) : 0 < constant m := by
  have := price_pos m
  unfold constant
  positivity

theorem real_lower {m : ℕ} (hm : 2 ≤ m) :
    ∀ᶠ n : ℕ in atTop,
      constant m * (n:ℝ)^(m-1) ≤ ((reps (A m) (m+1) n).card : ℝ) := by
  apply (rich hm).mono
  intro n h
  have p := price_pos m
  rw [constant,inv_mul_le_iff₀ (by positivity)]
  exact_mod_cast h

theorem upper_often {m : ℕ} (hm : 2 ≤ m) :
    ∃ᶠ n : ℕ in atTop, (allReps (A m) (m+1) n).card ≤ n^(m-1) := by
  intro h
  obtain ⟨l,hl⟩ := eventually_atTop.mp h
  apply hl (test m l) (test_large m l).le
  have := pin_large m l
  have := test_large m l
  exact (test_upper hm l).trans (Nat.pow_le_pow_left (by omega) _)

end Powers

/-- A lower bound of critical size, with three minimality conventions.
The lower count uses distinct summands only. The matching upper bound
infinitely often counts all multisets of at most h terms. -/
theorem critical_counterexample (h : ℕ) (hh : 3 ≤ h) :
    ∃ A : Set ℕ, 0 ∉ A ∧ ¬ Basis A (h-1) ∧ Distinct A h ∧
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * (n:ℝ)^(h-2) ≤ ((reps A h n).card : ℝ)) ∧
      (∃ᶠ n : ℕ in atTop, (allReps A h n).card ≤ n^(h-2)) ∧
      (¬ ∃ B ⊆ A, Minimal Basis B h) ∧
      (¬ ∃ B ⊆ A, Minimal Exact B h) ∧
      (¬ ∃ B ⊆ A, Minimal Distinct B h) := by
  cases h with
  | zero => omega
  | succ m =>
    have hm : 2 ≤ m := by omega
    exact ⟨Powers.A m,Powers.positive m,Powers.least hm,Powers.distinct hm,
      ⟨Powers.constant m,Powers.constant_pos _,Powers.real_lower hm⟩,Powers.upper_often hm,
      Powers.no_minimal hm,Powers.no_minimal_exact hm,Powers.no_minimal_distinct hm⟩

/-- For any order at least three, every positive constant suffices
for a given power precisely when the exponent exceeds h−2. -/
theorem power_iff {h : ℕ} (hh : 3 ≤ h) (α : ℝ) :
    PowerForces h α ↔ ((h-2:ℕ):ℝ) < α := by
  constructor
  · intro all
    by_contra! ha
    obtain ⟨A,_,_,d,⟨c,hc,rich⟩,_,bad,_⟩ := critical_counterexample h hh
    apply bad
    apply all c hc A d.basis
    apply (rich.and (eventually_ge_atTop 1)).mono
    rintro n ⟨e,hn⟩
    have u : (n:ℝ)^α ≤ (n:ℝ)^(h-2) := by
      simpa only [Real.rpow_natCast] using
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n) ha
    exact (mul_le_mul_of_nonneg_left u hc.le).trans
      (e.trans (Nat.cast_le.mpr (count_le _ _ _)))
  · exact above_power (by omega)

end RichBasis
