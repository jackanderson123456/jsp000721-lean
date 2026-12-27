import RichBasis.Wide.Positions

/-!
# Angles at fixed and moving positions
-/

namespace RichBasis.Wide

open Finset Filter Powers
noncomputable section
variable {m : ℕ}

open Size
open scoped Classical

namespace World
variable (w : World m)

variable {i j k : ℕ}

theorem fixed_track (i : ℕ) (u : Key m) (v : w.P.Stock) (hk : k < w.P.K) :
    Near (turn m) (wave (w.θ i) (w.fixed u v + w.d*k))
      (w.P.fixedAngle (w.P.run i) u v + k*w.P.step) w.P.tol := by
  have g : Near (turn m) (wave (w.θ i) (w.fixed u v))
      (w.P.fixedAngle (w.P.run i) u v) (accuracy w.P) :=
    w.pos.hit i (.inl (u,v)) ((w.P.before _ _).le.trans (w.P.mark_le _))
  exact w.P.tracks (g.mono (by linarith [accuracy_le w.P,w.P.tpos])) (w.track i) (by omega)

theorem mobile_angle (hj : j ≤ i) (g : w.P.Group) (v : Fin w.P.t) :
    Near (turn m) (wave (w.θ i) (w.mobile j g v))
      (w.P.mobileAngle i j g v) (w.P.tol/2) := by
  have f : Near (turn m) (wave (w.θ i) (w.extra j g v)) (w.P.mobileAngle i j g v)
      (accuracy w.P) := w.pos.hit i (.inr (j,some (g,v)))
    ((w.P.within _ _).2.le.trans (w.P.mark_mono.monotone hj))
  have u : Near (turn m) (wave (w.θ i) (w.s.V j)) 0 (accuracy w.P) :=
    w.pos.hit i (.inr (j,none)) (w.P.mark_mono.monotone hj)
  have k : w.multiplier g ≤ (ratioN m+60)*factor m := by
    cases g with
    | none => exact Nat.mul_le_mul_right _ (show ratioN m+3 ≤ ratioN m+60 by omega)
    | some q => exact Nat.mul_le_mul_right _ (show 55 ≤ ratioN m+60 by omega)
  have h := f.add (u.mul (w.multiplier g))
  rw [mul_zero,add_zero] at h
  rw [mobile,wave_add,wave_mul]
  exact h.mono (by linarith [accuracy_mul w.P k,accuracy_le w.P])

theorem mobile_track (hj : j ≤ i) (g : w.P.Group) (v : Fin w.P.t)
    (hk : k < w.P.pinLen) :
    Near (turn m) (wave (w.θ i) (w.mobile j g v + w.d*k))
      (w.P.mobileAngle i j g v + k*w.P.step) w.P.tol :=
  w.P.tracks (w.mobile_angle hj g v) (w.track i) (Nat.le_of_lt_succ hk)

theorem low_track (i : ℕ) (hk : k < w.P.W) :
    Near (turn m) (wave (w.θ i) (w.d*k)) 0 (1/20) := by
  have h := w.P.kw
  have hw : (k:ℝ) ≤ w.P.W := by exact_mod_cast hk.le
  have mult := mul_le_mul_of_nonneg_right hw w.P.spos.le
  have lo := mul_nonneg (Nat.cast_nonneg k) w.P.spos.le
  have upper : (k:ℝ)*w.P.step ≤ 1/100 := by linarith [w.P.ws,wide_le m]
  have small := w.P.drift_ok (j := k) (by omega)
  have t := w.P.tol_le
  rw [wave_mul]
  exact ((w.track i).mul k).move (by linarith) (by linarith)

theorem current_shift (i : ℕ) (g : Fin w.P.nets.q) (v : Fin w.P.t) :
    Near (turn m) (wave (w.θ i) (w.mobile i (some g) v)) (w.P.nets.shift g) (1/100) := by
  have h := w.mobile_angle (le_refl i) (some g) v
  simpa [Plan.mobileAngle] using h.mono (s := 1/100) (by linarith [w.P.tol_le])

theorem old_phase (j : ℕ) (g : w.P.Group) (v : Fin w.P.t) :
    ∀ᶠ i in atTop, Near (turn m)
      (wave (w.θ i) (w.mobile j g v + w.d*w.P.K)) (pole m+1) (1/100) := by
  apply ((w.P.old_angle j).and (eventually_ge_atTop j)).mono
  rintro i ⟨a,h⟩
  have k : w.P.K < w.P.pinLen := by unfold pinLen; omega
  have t := w.mobile_track h g v k
  rw [a,w.P.ks] at t
  exact t.mono (by linarith [w.P.tol_le])

end World

end
end RichBasis.Wide
