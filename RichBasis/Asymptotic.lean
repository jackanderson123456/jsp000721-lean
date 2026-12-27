import RichBasis.Construction
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Real-valued comparison functions

For any prescribed little-oh function, the same set works for *all*
constant multiples of that function and all finite deletions.
-/

namespace RichBasis

open Filter Asymptotics

private theorem choose_loss {k : ℕ} {f : ℕ → ℝ}
    (hf : f =o[atTop] (fun n : ℕ => (n : ℝ)^k)) :
    ∃ g : ℕ → ℕ, Tendsto g atTop atTop ∧
      ∀ n, (g n : ℝ)^2 * |f n| ≤ (n : ℝ)^k := by
  classical
  let p (n a : ℕ) := (a : ℝ)^2 * |f n| ≤ (n : ℝ)^k
  let g (n : ℕ) := Nat.findGreatest (p n) n
  refine ⟨g, tendsto_atTop.mpr ?_,?_⟩
  · intro t
    have hp : 0 < ((t : ℝ)+1)^2 := by positivity
    apply ((hf.bound (inv_pos.mpr hp)).and (eventually_ge_atTop t)).mono
    rintro n ⟨hn,ht⟩
    rw [Real.norm_eq_abs,norm_pow,Real.norm_natCast] at hn
    have hu := (le_inv_mul_iff₀ hp).mp hn
    apply Nat.le_findGreatest ht
    unfold p
    exact (mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) t])
      (abs_nonneg _)).trans hu
  · intro n
    exact Nat.findGreatest_spec (P := p n) (Nat.zero_le n) (by
      unfold p
      rw [Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),zero_mul]
      positivity)

private theorem compare_loss {f : ℕ → ℝ} {g r : ℕ → ℕ} {k : ℕ}
    (hg : Tendsto g atTop atTop)
    (hu : ∀ n, (g n : ℝ)^2 * |f n| ≤ (n : ℝ)^k)
    (hr : ∀ᶠ n : ℕ in atTop, n^k ≤ g n * r n) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, c * |f n| ≤ (r n : ℝ) := by
  have ht : Tendsto (fun n => (g n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hg
  apply (hr.and (tendsto_atTop.mp ht (max c 1))).mono
  rintro n ⟨hn,hc⟩
  obtain ⟨hc',hp⟩ := max_le_iff.mp hc
  have hn' : (n : ℝ)^k ≤ (g n : ℝ) * r n := by exact_mod_cast hn
  apply (mul_le_mul_of_nonneg_right hc' (abs_nonneg (f n))).trans
  apply le_of_mul_le_mul_left _ (by linarith : (0 : ℝ) < g n)
  rw [← mul_assoc, ← sq]
  exact (hu n).trans hn'

/-- The quantitative theorem for arbitrary prescribed subcritical growth.
The comparison function may oscillate. The set A does not depend on B or c. -/
theorem subcritical (h : ℕ) (hh : 3 ≤ h) {f : ℕ → ℝ}
    (hf : f =o[atTop] (fun n : ℕ => (n : ℝ)^(h-2))) :
    ∃ A : Set ℕ, Robust A h ∧
      ∀ B : Set ℕ, (A \ B).Finite → ∀ c : ℝ,
        ∀ᶠ n : ℕ in atTop, c * |f n| ≤ ((reps B h n).card : ℝ) := by
  obtain ⟨g,hg,hu⟩ := choose_loss hf
  obtain ⟨A,ha,hr⟩ := arbitrary_loss h hh hg
  exact ⟨A,ha,fun B hb c => compare_loss hg hu (r := fun n => (reps B h n).card)
    (hr B hb) c⟩

theorem logarithmic (h : ℕ) (hh : 3 ≤ h) :
    ∃ A : Set ℕ, Robust A h ∧ ∀ c : ℝ, 0 < c →
      ∀ᶠ n : ℕ in atTop, c * Real.log n ≤ ((reps A h n).card : ℝ) := by
  have hf : (fun n : ℕ => Real.log n) =o[atTop]
      (fun n : ℕ => (n : ℝ)^(h-2)) := by
    have hp : 0 < ((h-2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < h-2)
    simpa only [Function.comp_def,Real.rpow_natCast] using
      (isLittleO_log_rpow_atTop hp).comp_tendsto
        (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨A,ha,hr⟩ := subcritical h hh hf
  refine ⟨A,ha,fun c hc => ?_⟩
  exact (hr A (by simp) c).mono fun n hn =>
    (mul_le_mul_of_nonneg_left (le_abs_self _) hc.le).trans hn

end RichBasis
