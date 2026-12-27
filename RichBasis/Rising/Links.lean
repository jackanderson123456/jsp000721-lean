import RichBasis.Rising.Bands

/-!
# The paired anchors and their replacement banks
-/

namespace RichBasis.Rising

open Finset Filter Powers
open Wide hiding World Layout Plan Block
open Wide.Size
open scoped Classical
noncomputable section
variable {m : ℕ}

open Design

namespace Site
variable (w : Site m)
variable {i j k v : ℕ}

variable {p : Tip} {q : w.P.Cell}

def link (p : Tip) (q : w.P.Cell) (v : ℕ) :=
  w.tip p + w.val q.1 q.2 - w.val (w.P.mate p q) v

theorem sum_late (p : Tip) (q : w.P.Cell) (h : i < w.P.topAge p q) :
    400*w.s.N i < w.tip p + w.val q.1 q.2 := by
  rcases lt_max_iff.mp h with r|r
  · have t : 400*w.s.N i < w.tip p := w.point_late r (some none) p.2
    omega
  · have t := w.val_late (d := q.1) r q.2
    omega

theorem link_lt (hp : tipOK m p) (q : w.P.Cell) (v : ℕ) :
    w.val (w.P.mate p q) v < w.tip p + w.val q.1 q.2 := by
  have g : w.P.topAge p q - 1 < w.P.topAge p q := by have := hp.1; unfold topAge; omega
  have := w.sum_late p q g
  have := w.mate_small p q v
  have := w.s.vu (w.P.topAge p q - 1)
  have := w.s.un (w.P.topAge p q - 1)
  omega

theorem link_pos (hp : tipOK m p) (q : w.P.Cell) (v : ℕ) :
    0 < w.link p q v := Nat.sub_pos_of_lt (w.link_lt hp q v)

theorem link_eq (hp : tipOK m p) (q : w.P.Cell) (v : ℕ) :
    w.tip p + w.val q.1 q.2 = w.link p q v + w.val (w.P.mate p q) v :=
  (Nat.sub_add_cancel (w.link_lt hp q v).le).symm

theorem link_late (hp : tipOK m p) (q : w.P.Cell) (v : ℕ)
    (h : i < w.P.topAge p q) :
    300*w.s.N i < w.link p q v := by
  let j := w.P.topAge p q - 1
  have g : j < w.P.topAge p q := by unfold j; omega
  have r : w.s.N i ≤ w.s.N j := by
    rw [w.s.price,w.s.price]
    exact Nat.mul_le_mul_left _ (w.s.vmono.monotone (by unfold j; omega))
  have := w.sum_late p q g
  have a : w.val (w.P.mate p q) v < w.s.V j := w.mate_small p q v
  have := w.s.vu j
  have := w.s.un j
  have := w.link_eq hp q v
  omega

theorem link_band (hp : tipOK m p) (hq : w.P.ordinary q) (v : ℕ) :
    let j := w.P.topAge p q
    w.link p q v ≤ 59*w.s.U j ∨
      (w.s.N j + 2*w.s.U j ≤ w.link p q v ∧ w.link p q v ≤ w.s.N j + 62*w.s.U j) := by
  intro j
  have a : p.1 ≤ j := le_max_left _ _
  have b : q.1.1 ≤ j := le_max_right _ _
  have f : w.val q.1 q.2 ≤ 58*w.s.U j :=
    (w.ordinary_bound hq).trans (Nat.mul_le_mul_left _ (w.s.umono.monotone b))
  have t := w.link_eq hp q v
  have r : w.val (w.P.mate p q) v < w.s.V j := w.mate_old hp q v
  have := w.s.vu j
  rcases a.eq_or_lt with e|g
  · have z := w.tip_band p
    rw [e] at z
    right; constructor <;> omega
  · have := w.s.earlier g
    have := w.tip_bound p
    left; omega

theorem link_bound (hp : tipOK m p) (hq : w.P.ordinary q) (v : ℕ) :
    w.link p q v ≤ 2*w.s.N (w.P.topAge p q) := by
  have := w.s.un (w.P.topAge p q)
  rcases w.link_band hp hq v with e|⟨e,g⟩ <;> omega

theorem link_inj (hp : tipOK m p) (q : w.P.Cell) {u v : ℕ}
    (a : u < cap m (w.P.topAge p q-1)) (b : v < cap m (w.P.topAge p q-1))
    (h : w.link p q u = w.link p q v) : u = v := by
  apply w.val_inj (w.P.mate p q) a b
  have := w.link_eq hp q u
  have := w.link_eq hp q v
  omega

theorem link_tag (hp : tipOK m p) (q : w.P.Cell) (v : ℕ) :
    tag m (w.link p q v) = post (pinKey m) := by
  have g : tag m (w.val (w.P.mate p q) v) = post (w.P.keyOf q.1) := w.val_tag _ _
  rw [link,tag,stamp_sub _ _ (w.link_lt hp q v).le,stamp_add]
  change tag m (w.tip p) + tag m (w.val q.1 q.2) - tag m (w.val (w.P.mate p q) v) = _
  rw [w.tip_tag,w.val_tag q.1,g,add_sub_cancel_right]

theorem link_near (hp : tipOK m p) (hq : w.P.ordinary q)
    (l : w.P.topAge p q ≤ i) (h : v < cap m (w.P.topAge p q-1)) :
    Near (turn m) (wave (w.θ i) (w.link p q v)) (w.P.merged i p q v) w.P.tol := by
  have t := w.tip_near ((le_max_left _ _).trans l) hp
  have z := w.val_near (q := q) ((le_max_right _ _).trans l) hq.1
  have r := w.val_near (q := (w.P.mate p q,v)) ((Nat.sub_le _ 1).trans l)
    ⟨(w.P.mate_test hq).1,h⟩
  rw [link,wave_sub _ (w.link_lt hp q v).le,wave_add]
  exact ((t.add z).sub r).mono (by linarith [w.P.tpos])

end Site

end
end RichBasis.Rising
