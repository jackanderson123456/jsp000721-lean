import RichBasis.Wide.World

/-!
# Spacing of the usable anchor positions
-/

namespace RichBasis.Wide

open Finset Filter Powers
noncomputable section
variable {m : ℕ}

open Size
open scoped Classical

namespace World
variable (w : World m)

variable {i j k l : ℕ}

theorem fixed_small (u : Key m) (v : w.P.Stock) (i : ℕ) (hk : k < w.P.K) :
    0 < w.fixed u v + w.d*k ∧ w.fixed u v + w.d*k ≤ 2*w.s.V i := by
  have a : period m + w.d*(2*w.P.K) < w.fixed u v := w.pos.pos (.inl (u,v))
  have b : w.fixed u v < w.s.V i :=
    w.pos.mono ((w.P.before (u,v) i).trans_le (w.P.mark_le i))
  have := Nat.mul_le_mul_left w.d (show k ≤ 2*w.P.K by omega)
  omega

theorem low_small (u : Key m) (i : ℕ) (hk : k < w.P.K) :
    0 < anchor u + w.d*k ∧ anchor u + w.d*k ≤ 2*w.s.V i := by
  have := w.big i
  have := Nat.mul_le_mul_left w.d (show k ≤ 2*w.P.K by omega)
  have := anchor_spec u
  omega

theorem mobile_small (j : ℕ) (g : w.P.Group) (v : Fin w.P.t) (hk : k < w.P.pinLen) :
    0 < w.extra j g v + w.d*k ∧ w.extra j g v + w.d*k ≤ 2*w.s.V j := by
  have a : period m + w.d*(2*w.P.K) < w.extra j g v := w.pos.pos (.inr (j,some (g,v)))
  have b : w.extra j g v < w.s.V j := w.pos.mono (w.P.within (g,v) j).2
  have := Nat.mul_le_mul_left w.d (show k ≤ 2*w.P.K from Nat.le_of_lt_succ hk)
  omega

theorem mobile_low (j : ℕ) (g : Fin w.P.nets.q) (v : Fin w.P.t) (hk : k < w.P.pinLen) :
    55*w.s.U j ≤ w.mobile j (some g) v + w.d*k ∧
    w.mobile j (some g) v + w.d*k ≤ 56*w.s.U j := by
  have := w.mobile_small j (some g) v hk
  have := w.s.vu j
  have e : w.mobile j (some g) v = w.extra j (some g) v + 55*w.s.U j := by
    change _ + w.s.V j * (55*factor m) = _
    rw [Scales.U]; ring
  rw [e]; omega

theorem mobile_high (j : ℕ) (v : Fin w.P.t) (hk : k < w.P.pinLen) :
    w.s.N j + 3*w.s.U j ≤ w.mobile j none v + w.d*k ∧
    w.mobile j none v + w.d*k ≤ w.s.N j + 4*w.s.U j := by
  have := w.mobile_small j none v hk
  have := w.s.vu j
  have e : w.mobile j none v = w.extra j none v + (w.s.N j + 3*w.s.U j) := by
    change _ + w.s.V j * ((ratioN m+3)*factor m) = _
    rw [w.s.ratio,Scales.U]; ring
  rw [e]; omega

theorem mobile_range (j : ℕ) (g : w.P.Group) (v : Fin w.P.t) (hk : k < w.P.pinLen) :
    55*w.s.U j ≤ w.mobile j g v + w.d*k ∧ w.mobile j g v + w.d*k ≤ 2*w.s.N j := by
  have := w.s.un j
  cases g with
  | some g => have := w.mobile_low j g v hk; omega
  | none => have := w.mobile_high j v hk; omega

theorem old_mobile (g : w.P.Group) (v : Fin w.P.t) (hj : j < i) (hk : k < w.P.pinLen) :
    0 < w.mobile j g v + w.d*k ∧ w.mobile j g v + w.d*k ≤ 2*w.s.V i := by
  have := w.mobile_range j g v hk
  have := w.s.upos j
  have := w.s.earlier hj
  omega

theorem slot_inj {s t : w.P.Slot} (hk : k ≤ 2*w.P.K) (hl : l ≤ 2*w.P.K)
    (e : w.pos.val s + w.d*k = w.pos.val t + w.d*l) : s = t := by
  have lt {r q : w.P.Slot} {b : ℕ} (h : w.P.idx r < w.P.idx q)
      (hb : b ≤ 2*w.P.K) : w.pos.val r + w.d*b < w.pos.val q := by
    have a : period m + w.d*(2*w.P.K) < w.pos.val r := w.pos.pos r
    have := Nat.mul_le_mul_left w.d hb
    have := Nat.mul_le_mul_right (w.pos.val r) (spacing_two m)
    have := w.pos.sep h
    omega
  rcases lt_trichotomy (w.P.idx s) (w.P.idx t) with h|h|h
  · have := lt h hk; omega
  · exact w.P.idx_inj h
  · have := lt h hl; omega

theorem fixed_inj {u : Key m} {v v' : w.P.Stock} (hk : k < w.P.K) (hl : l < w.P.K)
    (e : w.fixed u v + w.d*k = w.fixed u v' + w.d*l) : v = v' :=
  (Prod.mk.inj (Sum.inl.inj (w.slot_inj (s := .inl (u,v)) (t := .inl (u,v'))
    (by omega) (by omega) e))).2

theorem mobile_inj {g : w.P.Group} {v v' : Fin w.P.t} (hk : k < w.P.pinLen)
    (hl : l < w.P.pinLen)
    (e : w.mobile i g v + w.d*k = w.mobile i g v' + w.d*l) : v = v' := by
  rw [mobile,mobile,add_right_comm _ (w.s.V i * _),add_right_comm (w.extra i g v') _] at e
  have h := w.slot_inj (s := .inr (i,some (g,v))) (t := .inr (i,some (g,v')))
    (Nat.le_of_lt_succ hk) (Nat.le_of_lt_succ hl) (Nat.add_right_cancel e)
  simpa using h

theorem offset_inj (a : ℕ) : Function.Injective (fun j => a + w.d*j) := by
  intro i j e
  exact Nat.eq_of_mul_eq_mul_left w.pos_d (Nat.add_left_cancel e)

end World

end
end RichBasis.Wide
