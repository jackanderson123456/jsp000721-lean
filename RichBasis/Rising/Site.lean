import RichBasis.Rising.Slots
import RichBasis.Wide.Rotation

/-!
# Realizing positions with the prescribed residues and phases
-/

namespace RichBasis.Rising

open Finset Filter Powers
open Wide hiding World Layout Plan Block
open Wide.Size
open scoped Classical
noncomputable section
variable {m : ℕ}

open Design
def fineness (P : Design m) : ℝ := P.tol / (20*((ratioN m:ℝ)+60)*Wide.factor m)

theorem fineness_pos (P : Design m) : 0 < fineness P := by
  have := P.tpos; have := factor_pos m
  unfold fineness
  positivity

theorem fineness_mul (P : Design m) {k : ℕ} (h : k ≤ (ratioN m + 60)*Wide.factor m) :
    (k:ℝ)*fineness P ≤ P.tol/20 := by
  have p := fineness_pos P; have := factor_pos m
  have ht : (k:ℝ) ≤ ((ratioN m:ℝ)+60)*Wide.factor m := by exact_mod_cast h
  have pp : (0:ℝ) < Wide.factor m := Nat.cast_pos.mpr (factor_pos m)
  have pq : (0:ℝ) ≤ ratioN m := Nat.cast_nonneg _
  have pos : (0:ℝ) < 20*((ratioN m:ℝ)+60)*Wide.factor m :=
    mul_pos (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos pq (by norm_num))) pp
  have e : fineness P * (20*((ratioN m:ℝ)+60)*Wide.factor m) = P.tol := div_mul_cancel₀ P.tol pos.ne'
  linarith [mul_le_mul_of_nonneg_right ht p.le]

theorem fineness_le (P : Design m) : fineness P ≤ P.tol/20 := by
  simpa using fineness_mul P (k := 1) (Nat.mul_pos (by omega) (factor_pos m))


structure Site (m : ℕ) where
  P : Design m
  M : ℕ
  R : Rotation m M P.toSize
  pos : P.Offsets R.bot R.top (fineness P) (spacing m) (period m)

namespace Site
variable (w : Site m)
variable {i j k v : ℕ}

def s : Scales m where
  hm := w.P.hm
  V i := w.pos.val ⟨i,none⟩
  large i := w.pos.pos ⟨i,none⟩
  sep h := w.pos.sep (w.P.stop_mono h)

def controlled : Prop :=
  ∃ D : ℕ, 2 ≤ D ∧ ∀ j, w.s.V j ≤ D^(w.P.stop j+1)

theorem controlled_site (hm : 2 ≤ m) : ∃ x : Site m, x.controlled := by
  let s : Size m := ⟨hm,1,le_rfl⟩
  obtain ⟨net⟩ := s.nets_exist
  let P : Design m := ⟨s,net⟩
  obtain ⟨M,_,h⟩ := rotation_exists hm
  obtain ⟨R⟩ := h P.toSize
  obtain ⟨pos,d⟩ := P.offsets_exist R.room (fineness_pos P) (spacing m) (period m)
  exact ⟨⟨P,M,R,pos⟩,d⟩

theorem exists_site (hm : 2 ≤ m) : Nonempty (Site m) := by
  obtain ⟨x,_⟩ := controlled_site hm
  exact ⟨x⟩

def θ := w.pos.θ

theorem dense_at (i : ℕ) : Dense m w.R.fineGap (w.θ i) (slit m (w.P.radius i)) :=
  w.R.fine _ (w.pos.slope i).1 (w.pos.slope i).2

theorem vcode (j : ℕ) : code m (w.s.V j) = 0 := by
  have h : tag m (w.s.V j) = post (padKey m) := w.pos.label ⟨j,none⟩
  rw [tag,stamp,one_smul] at h
  exact add_right_cancel (h.trans (zero_add _).symm)

def raw (j : ℕ) (e : w.P.Kind) (v : ℕ) := w.pos.val (w.P.place j e v)

theorem raw_small (j : ℕ) (e : w.P.Kind) (v : ℕ) :
    0 < w.raw j e v ∧ w.raw j e v < w.s.V j :=
  ⟨(period_pos _).trans (w.pos.pos _),w.pos.mono (w.P.place_bounds j e v).2⟩

theorem raw_late (h : i < j) (e : w.P.Kind) (v : ℕ) :
    400*w.s.N i < w.raw j e v := by
  have g : spacing m * w.s.V i < w.raw j e v :=
    w.pos.sep ((w.P.advances h).trans_le (w.P.place_bounds j e v).1)
  have eq : 400*(m+1)*w.s.N i = spacing m * w.s.V i := by rw [w.s.price,spacing,rate]; ring
  exact (Nat.mul_le_mul_right _ (show 400 ≤ 400*(m+1) by omega)).trans_lt (eq.trans_lt g)

theorem raw_inj (j : ℕ) (e : w.P.Kind) {u v : ℕ} (a : u < cap m j)
    (b : v < cap m j) (h : w.raw j e u = w.raw j e v) : u = v := by
  apply w.P.place_inj a b (e := e)
  apply w.P.idx_inj
  rcases lt_trichotomy (w.P.idx (w.P.place j e u)) (w.P.idx (w.P.place j e v)) with l|t|g
  · exact (ne_of_lt (w.pos.mono l) h).elim
  · exact t
  · exact (ne_of_lt (w.pos.mono g) h.symm).elim

def units : w.P.Kind → ℕ
  | none => Wide.factor m
  | some none => (ratioN m+3)*Wide.factor m
  | some (some (.inl (.inr none))) => (ratioN m+3)*Wide.factor m
  | some (some (.inl (.inr (some _)))) => 55*Wide.factor m
  | _ => 0

theorem units_le (e : w.P.Kind) : w.units e ≤ (ratioN m+60)*Wide.factor m := by
  have a := Nat.mul_le_mul_right (Wide.factor m) (show ratioN m+3 ≤ ratioN m+60 by omega)
  have b := Nat.mul_le_mul_right (Wide.factor m) (show 55 ≤ ratioN m+60 by omega)
  have c := Nat.le_mul_of_pos_left (Wide.factor m) (show 0 < ratioN m+60 by omega)
  unfold units
  split <;> omega

def pointAt (j : ℕ) (e : w.P.Kind) (v : ℕ) := w.raw j e v + w.s.V j*w.units e

theorem point_inj (j : ℕ) (e : w.P.Kind) {u v : ℕ} (a : u < cap m j)
    (b : v < cap m j) (h : w.pointAt j e u = w.pointAt j e v) : u = v :=
  w.raw_inj j e a b (Nat.add_right_cancel h)

theorem point_pos (j : ℕ) (e : w.P.Kind) (v : ℕ) : 0 < w.pointAt j e v :=
  (w.raw_small j e v).1.trans_le (Nat.le_add_right _ _)

theorem point_late (h : i < j) (e : w.P.Kind) (v : ℕ) :
    400*w.s.N i < w.pointAt j e v := (w.raw_late h e v).trans_le (Nat.le_add_right _ _)

theorem point_tagged (j : ℕ) (e : w.P.Kind) (v : ℕ) :
    tag m (w.pointAt j e v) = post (w.P.labelOf e) :=
  (tag_shift (w.vcode _) _ _).trans (w.pos.label (w.P.place j e v))

theorem point_track (h : j ≤ i) (e : w.P.Kind) (hv : v < cap m j) :
    Near (turn m) (wave (w.θ i) (w.pointAt j e v)) (w.P.assigned i j e v) (w.P.tol/10) := by
  have f : Near (turn m) (wave (w.θ i) (w.raw j e v)) (w.P.assigned i j e v)
      (fineness w.P) := by
    rw [← w.P.place_phase i e hv]
    exact w.pos.hit i _ ((w.P.place_bounds j e v).2.le.trans (w.P.stop_mono.monotone h))
  have g : Near (turn m) (wave (w.θ i) (w.s.V j)) 0 (fineness w.P) :=
    w.pos.hit i ⟨j,none⟩ (w.P.stop_mono.monotone h)
  have z := f.add (g.mul (w.units e))
  rw [mul_zero,add_zero] at z
  rw [pointAt,wave_add,wave_mul]
  exact z.mono (by linarith [fineness_mul w.P (w.units_le e),fineness_le w.P])

end Site

end
end RichBasis.Rising
