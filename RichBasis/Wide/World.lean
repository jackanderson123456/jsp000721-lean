import RichBasis.Wide.Offsets
import RichBasis.Wide.Scales
import RichBasis.Wide.Rotation
import RichBasis.Wide.Routing

/-!
# Placing every block and choosing the angles
-/

namespace RichBasis.Wide

open Finset Filter Powers
noncomputable section
variable {m : ℕ}

open Size
open scoped Classical

def accuracy (P : Plan m) : ℝ := P.tol / (4*((ratioN m:ℝ)+60)*factor m)

theorem accuracy_pos (P : Plan m) : 0 < accuracy P := by
  have := P.tpos; have := factor_pos m
  unfold accuracy
  positivity

theorem accuracy_mul (P : Plan m) {k : ℕ} (h : k ≤ (ratioN m + 60)*factor m) :
    (k:ℝ)*accuracy P ≤ P.tol/4 := by
  have p := accuracy_pos P; have := factor_pos m
  have ht : (k:ℝ) ≤ ((ratioN m:ℝ)+60)*factor m := by exact_mod_cast h
  have pp : (0:ℝ) < factor m := Nat.cast_pos.mpr (factor_pos m)
  have pq : (0:ℝ) ≤ ratioN m := Nat.cast_nonneg _
  have pos : (0:ℝ) < 4*((ratioN m:ℝ)+60)*factor m :=
    mul_pos (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos pq (by norm_num))) pp
  have e : accuracy P * (4*((ratioN m:ℝ)+60)*factor m) = P.tol := div_mul_cancel₀ P.tol pos.ne'
  linarith [mul_le_mul_of_nonneg_right ht p.le]

theorem accuracy_le (P : Plan m) : accuracy P ≤ P.tol/4 := by
  simpa using accuracy_mul P (k := 1) (Nat.mul_pos (by omega) (factor_pos m))

structure World (m : ℕ) where
  P : Plan m
  M : ℕ
  mp : 0 < M
  R : Rotation m M P.toSize
  pos : P.Offsets R.bot R.top (accuracy P) (spacing m) (period m + R.d*(2*P.K))

namespace World
variable (w : World m)

theorem realize (P : Plan m) (M : ℕ) (hp : 0 < M) (R : Rotation m M P.toSize) :
    ∃ w : World m, w.P = P ∧ w.M = M ∧ w.R.fineGap = R.fineGap := by
  obtain ⟨v⟩ := P.offsets_exist R.room (accuracy_pos P)
    (spacing m) (period m + R.d*(2*P.K))
  exact ⟨⟨P,M,hp,R,v⟩,rfl,rfl,rfl⟩

def s : Scales m where
  hm := w.P.hm
  V i := w.pos.val (.inr (i,none))
  large i := by have := w.pos.pos (.inr (i,none)); omega
  sep h := w.pos.sep (w.P.mark_mono h)

def θ (i : ℕ) := w.pos.θ i
def d := w.R.d

theorem big (i : ℕ) : period m + w.d*(2*w.P.K) < w.s.V i :=
  w.pos.pos (.inr (i,none))

theorem pos_d : 0 < w.d := w.R.dp
theorem cd : code m w.d = 0 := w.R.period_d
theorem track (i : ℕ) : Near (turn m) (wave (w.θ i) w.d) w.P.step w.P.drift :=
  w.R.tracks _ (w.pos.slope i).1 (w.pos.slope i).2

theorem wide_dense (i : ℕ) : Dense m w.M (w.θ i) (slit m (wide m)) :=
  w.R.coarse _ (w.pos.slope i).1 (w.pos.slope i).2

theorem fine_dense (i : ℕ) : Dense m w.R.fineGap (w.θ i) (slit m (w.P.step/10)) :=
  w.R.fine _ (w.pos.slope i).1 (w.pos.slope i).2

def fixed (u : Key m) (v : w.P.Stock) := w.pos.val (.inl (u,v))
def extra (j : ℕ) (g : w.P.Group) (l : Fin w.P.t) := w.pos.val (.inr (j,some (g,l)))
def multiplier (g : w.P.Group) : ℕ := g.elim ((ratioN m + 3)*factor m) (fun _ => 55*factor m)
def mobile (j : ℕ) (g : w.P.Group) (l : Fin w.P.t) :=
  w.extra j g l + w.s.V j * w.multiplier g

def target (i : ℕ) :=
  point (red m + post (w.P.key (w.P.run i)) - m • post (padKey m)) (w.s.N i) 0

theorem target_spec (i : ℕ) :
    w.s.N i < w.target i ∧ w.target i ≤ w.s.N i + period m := point_first _ _

theorem target_tag (i : ℕ) :
    stamp m (m+1) (w.target i) = red m + post (w.P.key (w.P.run i)) := by
  have e : tag m (w.target i) =
      red m + post (w.P.key (w.P.run i)) - m • post (padKey m) := point_tag _ _ _
  rw [stamp,add_smul,add_comm (m • _),← add_assoc]
  change tag m (w.target i) + m • post (padKey m) = _
  rw [e,sub_add_cancel]

theorem target_large (i : ℕ) : i < w.target i := by
  have h : i ≤ w.s.U i := w.s.umono.id_le i
  have := w.s.un i
  have := w.target_spec i
  omega

theorem vcode (i : ℕ) : code m (w.s.V i) = 0 := by
  have h : tag m (w.s.V i) = post (padKey m) := w.pos.label (.inr (i,none))
  rw [tag,stamp,one_smul] at h
  exact add_right_cancel (h.trans (zero_add _).symm)

theorem fixed_tag (u : Key m) (v : w.P.Stock) (k : ℕ) :
    tag m (w.fixed u v + w.d*k) = post u :=
  (tag_shift w.cd _ _).trans (w.pos.label (.inl (u,v)))

theorem mobile_base (j : ℕ) (g : w.P.Group) (l : Fin w.P.t) :
    tag m (w.mobile j g l) = post (pinKey m) :=
  (tag_shift (w.vcode _) _ _).trans (w.pos.label (.inr (j,some (g,l))))

theorem mobile_tag (j : ℕ) (g : w.P.Group) (l : Fin w.P.t) (k : ℕ) :
    tag m (w.mobile j g l + w.d*k) = post (pinKey m) :=
  (tag_shift w.cd _ _).trans (w.mobile_base _ _ _)

end World

end
end RichBasis.Wide
