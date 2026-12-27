import RichBasis.Strict.Growth

/-!
# The multiplier grows more slowly than every positive power
-/

namespace RichBasis.Strict

open Finset Threshold
noncomputable section
open scoped Classical


open Real Filter Asymptotics
variable {h : ℕ} {K c ε : ℝ}

def exponent (h : ℕ) := fraction (index h)

theorem exponent_eq (hh : 2 ≤ h) :
    exponent h = 1 - 1/((h:ℝ)*(h+2)) := by
  have g : (index h:ℝ)+1 = (h:ℝ)*(h+2) := by
    exact_mod_cast (show index h + 1 = h*(h+2) from
      Nat.sub_add_cancel (Nat.mul_pos (by omega) (by omega)))
  unfold exponent fraction
  rw [← g]
  field_simp
  ring

theorem positive_exp (hh : 2 ≤ h) : 0 < exponent h := by
  have g : 0 < index h := Nat.sub_pos_of_lt (by nlinarith)
  unfold exponent fraction
  positivity

def drift (h : ℕ) (K : ℝ) (n : ℕ) := exp (K*(log n)^(exponent h))

theorem small_drift (h : ℕ) (K : ℝ) (pe : 0 < ε) :
    drift h K =o[atTop] (fun n : ℕ => (n:ℝ)^ε) := by
  apply IsLittleO.of_bound
  intro c hc
  let d := ε/2
  have p : 0 < d := half_pos pe
  have g : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have f : Tendsto (fun n : ℕ => (log (n:ℝ))^(1-exponent h)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr (frac_lt _))).comp g
  have u : Tendsto (fun n : ℕ => (n:ℝ)^d) atTop atTop :=
    (tendsto_rpow_atTop p).comp tendsto_natCast_atTop_atTop
  apply ((eventually_gt_atTop 1).and
    ((f.eventually (eventually_ge_atTop (K/d))).and (u.eventually (eventually_ge_atTop (1/c))))).mono
  rintro n ⟨hn,v,w⟩
  have pn : 1 < (n:ℝ) := by exact_mod_cast hn
  have ln := log_pos pn
  have np : 0 < (n:ℝ) := by linarith
  have kb : K ≤ (log (n:ℝ))^(1-exponent h)*d := (div_le_iff₀ p).mp v
  have l : K*(log (n:ℝ))^(exponent h) ≤ log (n:ℝ)*d := by
    apply le_trans (mul_le_mul_of_nonneg_right kb (rpow_pos_of_pos ln _).le)
    rw [mul_right_comm,← rpow_add ln,sub_add_cancel,rpow_one]
  have t : drift h K n ≤ (n:ℝ)^d := by
    rw [drift,rpow_def_of_pos np]
    exact exp_le_exp.mpr l
  have a : 1 ≤ c*(n:ℝ)^d := (div_le_iff₀' hc).mp w
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by unfold drift; positivity),
      abs_of_pos (rpow_pos_of_pos np _)]
  calc
    _ ≤ (n:ℝ)^d := t
    _ ≤ c*(n:ℝ)^d*(n:ℝ)^d := le_mul_of_one_le_left (rpow_pos_of_pos np _).le a
    _ = _ := by rw [mul_assoc,← rpow_add np,show d+d=ε by unfold d; ring]

theorem transfer (hh : 2 ≤ h) (K : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ((n:ℝ)+1)^(h-2)*drift h K n ≤
      c*(n:ℝ)^(h-2)*drift h (K+1) n := by
  have g : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have f : Tendsto (fun n : ℕ => exp ((log (n:ℝ))^(exponent h))) atTop atTop :=
    tendsto_exp_atTop.comp ((tendsto_rpow_atTop (positive_exp hh)).comp g)
  apply ((eventually_ge_atTop 1).and (f.eventually (eventually_ge_atTop ((2:ℝ)^(h-2)/c)))).mono
  rintro n ⟨hn,b⟩
  have p : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have a : (2:ℝ)^(h-2) ≤ c*exp ((log (n:ℝ))^(exponent h)) :=
    (div_le_iff₀' hc).mp b
  unfold drift
  rw [add_mul K 1,one_mul,exp_add]
  calc
    _ ≤ (2*(n:ℝ))^(h-2)*exp (K*(log n)^(exponent h)) := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _)
        (exp_pos _).le
    _ ≤ (c*exp ((log (n:ℝ))^(exponent h)))*(n:ℝ)^(h-2)*exp (K*(log n)^(exponent h)) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a (by positivity)) (by positivity)
    _ = _ := by ring

end
end RichBasis.Strict
