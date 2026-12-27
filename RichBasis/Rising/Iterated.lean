import Mathlib.Analysis.SpecialFunctions.Log.Basic
import RichBasis.Rising.Speed

/-!
# Translating the two growth estimates into an iterated logarithm bound
-/

namespace RichBasis.Rising

open Finset Filter Powers
open Wide hiding World Layout Plan Block
open Wide.Size
open scoped Classical
noncomputable section
variable {m : ℕ}

open Real
variable {i n t : ℕ}

theorem logs_large :
    ∀ᶠ n : ℕ in atTop, 1 < (n:ℝ) ∧ 1 ≤ log (log (log (n:ℝ))) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have g : Tendsto (fun n : ℕ => log (log (log (n:ℝ)))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp (tendsto_log_atTop.comp h))
  exact (h.eventually (eventually_gt_atTop 1)).and (g.eventually (eventually_ge_atTop 1))

theorem growth_log (pn : 1 < (n:ℝ)) (a : n ≤ (i+3)^((i+3)^8))
    (b : i+3 ≤ t^(100*t)) : log (log (n:ℝ)) ≤ 900*t*log t := by
  have np : 0 < (n:ℝ) := by linarith
  have p : 0 < (i:ℝ)+3 := by positivity
  have u : (n:ℝ) ≤ ((i:ℝ)+3)^((i+3)^8:ℕ) := by exact_mod_cast a
  have g := log_le_log np u
  rw [log_pow] at g
  push_cast at g
  have x : log (n:ℝ) ≤ ((i:ℝ)+3)^9 := by
    rw [show ((i:ℝ)+3)^9 = ((i:ℝ)+3)^8*((i:ℝ)+3) from pow_succ _ _]
    exact g.trans (mul_le_mul_of_nonneg_left (log_le_self p.le) (by positivity))
  have y := log_le_log (log_pos pn) x
  have z := log_le_log p (show (i:ℝ)+3 ≤ (t:ℝ)^(100*t) by exact_mod_cast b)
  rw [log_pow] at y z
  push_cast at y z
  linarith

theorem growth_factor (pn : 1 < (n:ℝ)) (c : 1 ≤ log (log (log (n:ℝ)))) (pt : 5 ≤ t)
    (a : n ≤ (i+3)^((i+3)^8)) (b : i+3 ≤ t^(100*t)) :
    log (log (n:ℝ)) / log (log (log (n:ℝ))) ≤ 900*t := by
  have p : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  rw [div_le_iff₀ (by linarith : 0 < log (log (log (n:ℝ))))]
  rcases le_total (log (log (n:ℝ))) (t:ℝ) with l|l
  · exact l.trans ((show (t:ℝ) ≤ 900*t by linarith).trans
      (le_mul_of_one_le_right (by positivity) c))
  · exact (growth_log pn a b).trans (mul_le_mul_of_nonneg_left (log_le_log p l) (by positivity))

/-- The window index can always be paid for out of the free-arm count. -/
theorem enough_bins (s : Scales m) (M : ℕ) (hp : 0 < M) :
    ∀ᶠ i : ℕ in atTop, ∀ n, s.Window i n → i ≤ bins m n M := by
  let d := rate m * M
  have inc (k) : 2*s.U k ≤ s.U (k+1) := by
    have := s.earlier (show k < k+1 by omega)
    have := s.vu (k+1)
    have := s.un k
    omega
  have high : ∀ k ≥ 2*d, 2*d*(k-2*d) ≤ s.U k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have x := (show 2*d ≤ k from hk).trans (s.umono.id_le k)
      have y := inc k
      rw [show k+1-2*d = k-2*d+1 by omega,Nat.mul_add, Nat.mul_one]
      omega
  apply (eventually_ge_atTop (4*d)).mono
  intro i hi n win
  apply bins_ge hp
  change d*i ≤ _
  apply le_trans _ (high i (by omega) |>.trans win.1)
  calc
    d*i ≤ d*(2*(i-2*d)) := Nat.mul_le_mul_left d (by omega)
    _ = _ := by ring

end
end RichBasis.Rising
