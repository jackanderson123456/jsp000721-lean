import RichBasis.Threshold.Function
import RichBasis.Linear.Theorem

/-!
# The boundary among power conditions

The quantifier over positive constants is universal. The result at
order three uses one small constant at the endpoint. No assertion
about larger constants at the endpoint is implicit here.
-/

namespace RichBasis
open Filter Asymptotics

def PowerForces (h : ℕ) (α : ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ A : Set ℕ, Basis A h →
    (∀ᶠ n : ℕ in atTop, c*(n:ℝ)^α ≤ ((allReps A h n).card:ℝ)) →
    ∃ B ⊆ A, Minimal Basis B h

variable {h : ℕ} {α : ℝ}

theorem above_power (hh : 2 ≤ h) (ha : ((h-2:ℕ):ℝ) < α) : PowerForces h α := by
  intro c hc A _ growth
  obtain ⟨B,sub,_,_,m,_⟩ := power_sufficient (A := A) hh hc (sub_pos.mpr ha)
    (by rwa [add_sub_cancel])
  exact ⟨B,sub,m⟩

theorem below_power (hh : 3 ≤ h) (ha : α < ((h-2:ℕ):ℝ)) : ¬ PowerForces h α := by
  have small : (fun n : ℕ => (n:ℝ)^α) =o[atTop] (fun n : ℕ => (n:ℝ)^(h-2)) := by
    apply Asymptotics.IsLittleO.of_bound
    intro c hc
    have high := (tendsto_rpow_atTop (sub_pos.mpr ha)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    apply ((tendsto_atTop.mp high (1/c)).and (eventually_gt_atTop 0)).mono
    rintro n ⟨le,hn⟩
    have pn : (0:ℝ) < n := by exact_mod_cast hn
    have b : 1 ≤ c*((n:ℝ)^(((h-2:ℕ):ℝ)-α)) := (div_le_iff₀' hc).mp le
    rw [Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos pn _),norm_pow,Real.norm_natCast]
    calc
      _ ≤ c*((n:ℝ)^(((h-2:ℕ):ℝ)-α))*(n:ℝ)^α :=
        le_mul_of_one_le_left (Real.rpow_pos_of_pos pn _).le b
      _ = _ := by rw [mul_assoc,← Real.rpow_add pn,sub_add_cancel,Real.rpow_natCast]
  obtain ⟨A,r,g⟩ := subcritical h hh small
  intro all
  apply r.no_minimal
  apply all 1 one_pos A r.distinct.basis
  apply (g A (by simp) 1).mono
  intro n b
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_one).trans
    (b.trans (Nat.cast_le.mpr (count_le A h n)))

/-- At order three the critical exponent is 1, including failure
at exponent 1 when the constant can be arbitrarily small. -/
theorem third_power_iff : PowerForces 3 α ↔ 1 < α := by
  constructor
  · intro all
    by_contra! ha
    apply Linear.no_minimal
    apply all (1 / 1600000000000) (by norm_num) Linear.A Linear.distinct.basis
    apply (Linear.real_lower.and (eventually_ge_atTop 1)).mono
    rintro n ⟨b,hn⟩
    have e : (n:ℝ)^α ≤ n := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n) ha
    exact (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 1/1600000000000)).trans
      (b.trans (Nat.cast_le.mpr (count_le _ _ _)))
  · intro ha
    exact above_power (by decide) (by norm_num; exact ha)

end RichBasis
