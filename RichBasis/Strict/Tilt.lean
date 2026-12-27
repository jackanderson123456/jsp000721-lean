import RichBasis.Threshold.Power
import RichBasis.Strict.Setup

/-!
# Supplying a capped range of parameters from subpower growth
-/

namespace RichBasis.Strict

open Finset Threshold
noncomputable section
open scoped Classical


open Real Filter

variable {n h t D W s N : ℕ} {c : ℝ} {A : Set ℕ}

def fraction (s : ℕ) : ℝ := (s:ℝ)/((s:ℝ)+1)

theorem frac_lt (s : ℕ) : fraction s < 1 := by
  unfold fraction
  rw [div_lt_one (by positivity)]
  linarith

theorem tilted {x y d b : ℝ} (p : 0 ≤ x) (a : 0 ≤ d) (u : 1 ≤ b)
    (l : d*x ≤ y) (k : x ≤ b*d^s) :
    x ≤ b*y^(fraction s) := by
  have q : 0 ≤ y := (mul_nonneg a p).trans l
  have h : (y^(fraction s))^(s+1) = y^s := by
    rw [← Real.rpow_mul_natCast q, fraction,Nat.cast_add,Nat.cast_one,
      div_mul_cancel₀ _ (by positivity),Real.rpow_natCast]
  have bp : 0 < b := by linarith
  have le : x^(s+1) ≤ (b*y^(fraction s))^(s+1) := by
    rw [mul_pow,h,pow_succ x]
    calc
      _ ≤ x^s*(b*d^s) := mul_le_mul_of_nonneg_left k (by positivity)
      _ = b*(d*x)^s := by rw [mul_pow]; ring
      _ ≤ b^(s+1)*y^s := mul_le_mul
        (by rw [pow_succ]; exact le_mul_of_one_le_left bp.le (one_le_pow₀ u))
        (pow_le_pow_left₀ (by positivity) l _) (by positivity) (by positivity)
  by_contra! fail
  exact le.not_gt (pow_lt_pow_left₀ fail (by positivity) (Nat.succ_ne_zero _))

theorem log_cap (h : t ≤ 2^(W*D^s)) (pt : 0 < t) :
    log t ≤ (W:ℝ)*D^s := by
  have b : (t:ℝ) ≤ (2:ℝ)^(W*D^s) := by exact_mod_cast h
  have a := log_le_log (by positivity) b
  rw [log_pow] at a
  have z := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  push_cast at a
  exact a.trans (mul_le_of_le_one_right (by positivity) (by linarith))

theorem seven (u : 1 ≤ W) (p : 1 ≤ t) (low : t^D ≤ n) (top : t ≤ 2^(W*D^s)) :
    (t:ℝ)^7 ≤ exp (7*W * (log n)^(fraction s)) := by
  have z : (t:ℝ)^D ≤ n := by exact_mod_cast low
  have tp : 0 < (t:ℝ) := by exact_mod_cast p
  have b := log_le_log (by positivity) z
  rw [log_pow] at b
  have a := tilted (log_nonneg (by exact_mod_cast p)) (by positivity)
    (by exact_mod_cast u) b (log_cap top p)
  rw [← log_le_iff_le_exp (by positivity),log_pow]
  push_cast
  linarith

theorem truncated_supply
    (pw : 1 ≤ W)
    (growth : ∀ n ≥ N, ((n:ℝ)+1)^(h-2)*exp (7*W * (log n)^(fraction s)) ≤
      ((allReps A h n).card:ℝ))
    {U : ℕ} (nu : N ≤ U) {T : ℕ} (cap : T ≤ 2^(W*D^s)) :
    Bounded A h D U T := by
  intro n hn t ht a
  by_cases z : t = 0
  · simp [z]
  have pt : 1 ≤ t := by omega
  have f := seven pw pt a (ht.trans cap)
  have k : (t:ℝ)^6 ≤ (t:ℝ)^7 :=
    pow_le_pow_right₀ (by exact_mod_cast pt) (by decide)
  have r : (t:ℝ)^6*((n:ℝ)+1)^(h-2) ≤ ((allReps A h n).card:ℝ) := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (k.trans f) (by positivity :
      0 ≤ ((n:ℝ)+1)^(h-2))).trans (growth n (nu.trans hn))
  exact_mod_cast r

end
end RichBasis.Strict
