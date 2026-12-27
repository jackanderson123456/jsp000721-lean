import RichBasis.Rising.Site

/-!
# Shared offsets, block bases, pins and direct values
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

def offset (j : ℕ) := w.pointAt j none 0

def tip (p : Tip) := w.pointAt p.1 (some none) p.2

def base (j : ℕ) (e : w.P.Stem) (v : ℕ) := w.pointAt j (some (some e)) v

def bump (d : w.P.Line) : ℕ := d.2.1.elim (fun _ => w.offset d.2.2) (fun _ => 0)

def val (d : w.P.Line) (v : ℕ) := w.base d.1 d.2.1 v + w.bump d

theorem offset_eq (j : ℕ) : w.offset j = w.raw j none 0 + w.s.U j := by
  rw [offset,pointAt,Scales.U,units,Nat.mul_comm]

theorem offset_bounds (j : ℕ) : w.s.U j ≤ w.offset j ∧ w.offset j ≤ 2*w.s.U j := by
  rw [w.offset_eq]
  have := w.raw_small j none 0
  have := w.s.vu j
  omega

theorem cd (j : ℕ) : code m (w.offset j) = 0 := by
  have h : tag m (w.offset j) = post (padKey m) := w.point_tagged j none 0
  rw [tag,stamp,one_smul] at h
  exact add_right_cancel (h.trans (zero_add _).symm)

theorem offset_near (h : j ≤ i) :
    Near (turn m) (wave (w.θ i) (w.offset j)) (w.P.shine i j) (w.P.tol/10) :=
  w.point_track h none (v := 0) (by have := (cap_big m j).1; omega)

theorem low_track (i : ℕ) {j : ℕ} (h : j ≤ i) :
    Near (turn m) (wave (w.θ i) (w.offset j)) 0 (1/20) := by
  obtain ⟨a,b⟩ := w.P.shine_small i j
  have := w.P.tol_le
  exact (w.offset_near h).move (by linarith) (by linarith)

theorem tip_tag (p : Tip) : tag m (w.tip p) = post (pinKey m) := w.point_tagged p.1 (some none) p.2

theorem tip_near {p : Tip} (h : p.1 ≤ i) (g : tipOK m p) :
    Near (turn m) (wave (w.θ i) (w.tip p)) (tone m (w.P.tipTone i p)) (w.P.tol/10) :=
  w.point_track h (some none) g.2

theorem base_tag (j : ℕ) (e : w.P.Stem) (v : ℕ) :
    tag m (w.base j e v) = post (w.P.owner e) := w.point_tagged j (some (some e)) v

theorem base_near (h : j ≤ i) (e : w.P.Stem) (g : v < cap m j) :
    Near (turn m) (wave (w.θ i) (w.base j e v)) (w.P.baseAngle i (j,e,v)) (w.P.tol/10) :=
  w.point_track h (some (some e)) g

theorem val_inj (d : w.P.Line) {u v : ℕ} (a : u < cap m d.1) (b : v < cap m d.1)
    (h : w.val d u = w.val d v) : u = v :=
  w.point_inj d.1 (some (some d.2.1)) a b (Nat.add_right_cancel h)

theorem val_pos (d : w.P.Line) (v : ℕ) : 0 < w.val d v :=
  (w.point_pos d.1 (some (some d.2.1)) v).trans_le (Nat.le_add_right _ _)

theorem val_late {d : w.P.Line} (h : i < d.1) (v : ℕ) :
    400*w.s.N i < w.val d v :=
  (w.point_late h (some (some d.2.1)) v).trans_le (Nat.le_add_right _ _)

theorem bump_code (d : w.P.Line) : code m (w.bump d) = 0 := by
  rcases d with ⟨j,g|a,k⟩
  · exact w.cd k
  · change code m 0 = 0
    simp [code,funext_iff]

theorem val_tag (d : w.P.Line) (v : ℕ) : tag m (w.val d v) = post (w.P.keyOf d) := by
  have e : tag m (w.val d v) = tag m (w.base d.1 d.2.1 v) := by
    rw [val,tag,stamp,code_add,w.bump_code,add_zero]
    rfl
  exact e.trans (w.base_tag _ _ _)

theorem bump_near {d : w.P.Line} (h : d.2.2 ≤ i) :
    Near (turn m) (wave (w.θ i) (w.bump d)) (w.P.carry i d) (w.P.tol/10) := by
  rcases d with ⟨j,g|z,k⟩
  · exact w.offset_near h
  · change Near _ (wave _ 0) 0 _
    simp only [wave,Nat.cast_zero,mul_zero]
    exact (Near.zero _).mono (by linarith [w.P.tpos])

theorem val_near {q : w.P.Cell} (h : q.1.1 ≤ i) (g : w.P.valid q) :
    Near (turn m) (wave (w.θ i) (w.val q.1 q.2)) (w.P.ideal i q) (w.P.tol/5) := by
  have b := (w.base_near h q.1.2.1 g.2).add (w.bump_near (d := q.1) (g.1.2.1.trans h))
  rw [val,wave_add]
  exact b.mono (by linarith)

end Site

end
end RichBasis.Rising
