import RichBasis.Wide.ArmCount

/-!
# Count with the pivot in the low or striped region
-/

namespace RichBasis.Wide

open Finset Filter Powers
noncomputable section
variable {m : ℕ}

open Size
open scoped Classical

namespace World
variable (w : World m)

variable {n i a q M p : ℕ} {u : Key m} {X : Label m} {t r : ℝ}

theorem tsum (hr : 0 < r) :
    ((m-1:ℕ):ℝ)*slit m r ≤ r/100 :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (slit_pos hr _).le).trans
    (slit_mul hr.le m)

theorem pattern_count (win : w.s.Window i n) (ha : a ∈ w.A) (ts : tag m a = post u)
    (le : a ≤ n) (hx : Core X) (e : stamp m m (n-a) = X)
    (box : Balance m n (n-a) p) (size : p + m*width m n ≤ w.s.N i + 20*w.s.U i)
    (hr : 0 < r) (ru : r ≤ 1) (d : Dense m M (w.θ i) (slit m r))
    (many : M*q ≤ width m n) (mode : (t = 0 ∧ r ≤ w.P.radius i) ∨ t = hub m)
    (pivot : ∀ k ≤ n-a, m*(n-a-k)+m*p ≤ p+m*(n-a) →
      Near (turn m) (wave (w.θ i) k) ((m-1:ℕ)*t) ((m-1:ℕ)*slit m r) →
      w.OpenAt i w.pivot (n-a-k)) :
    Family w.A m n q a := by
  apply w.arm_count (t := t) win ha ts le hx e w.pivot (p/m) d many
  · intro j ne x l u angle
    obtain ⟨a1,b1,c1⟩ := box.free l u
    refine ⟨w.s.box_lower win a1,b1,.inr (.inr (.inr ⟨c1.trans size,?_⟩))⟩
    unfold Pattern
    rw [coord,if_neg ne,sub_zero,radiusAt,if_neg ne]
    rcases mode with ⟨rfl,k⟩|rfl
    · exact .inl (angle.mono (div_le_div_of_nonneg_right k (by positivity)))
    · exact .inr (angle.mono (slit_small _ _ hr ru))
  · intro k l u angle
    obtain ⟨a1,b1,c1,d1⟩ := box.pivot l u
    exact ⟨a1,w.s.box_lower win b1,c1,.inr (pivot k a1 d1 angle)⟩

theorem mixed_count (win : w.s.Window i n) (ha : a ∈ w.A) (ts : tag m a = post u)
    (small : a ≤ 2*w.s.V i) (hx : Core X) (e : stamp m m (n-a) = X)
    (many : w.M*q ≤ width m n)
    (near : n ≤ 100*(m+1)*w.s.N i)
    (lo : w.s.N i ≤ n-a+200*(m*w.s.U i)) (hi : n-a+110*w.s.U i ≤ w.s.N i) :
    Family w.A m n q a := by
  have b := w.s.mixed_box win small lo (by omega)
  have v : m*width m n ≤ m*w.s.V i := Nat.mul_le_mul_left m (w.s.local_width near)
  have vu := w.s.ueq i
  apply w.pattern_count (t := hub m) win ha ts (w.s.card_start win small).1 hx e b
    (by omega) (wide_pos m) (by linarith [wide_le m]) (w.wide_dense i) many (.inr rfl)
  intro k _ d _
  have g := Nat.mul_le_mul_left m hi
  rw [Nat.mul_add,Nat.mul_left_comm m 110] at g
  exact .inl (by omega)

theorem stripe_count (win : w.s.Window i n) (ha : a ∈ w.A) (ts : tag m a = post u)
    (small : a ≤ 2*w.s.V i) (hx : Core X) (e : stamp m m (n-a) = X)
    (hr : 0 < r) (ru : r ≤ 1) (d : Dense m M (w.θ i) (slit m r))
    (many : M*q ≤ width m n) (near : n ≤ 100*(m+1)*w.s.N i)
    (hi : n-a ≤ w.s.N i+13*w.s.U i)
    (case' : (r ≤ w.P.radius i ∧ Near (turn m) (w.phase i (n-a)) 0 (9*w.P.radius i/10)) ∨
      Near (turn m) (w.phase i (n-a)) (peak m) (1/2)) :
    Family w.A m n q a := by
  have b := w.s.self_box win small
  have v : m*width m n ≤ m*w.s.V i := Nat.mul_le_mul_left m (w.s.local_width near)
  have vu := w.s.ueq i
  have le := (w.s.card_start win small).1
  have s : n-a+m*width m n ≤ w.s.N i+20*w.s.U i := by omega
  have t := tsum (m := m) hr
  rcases case' with ⟨bound,angle⟩|angle
  · apply w.pattern_count (t := 0) win ha ts le hx e b s hr ru d many (.inl ⟨rfl,bound⟩)
    intro k kl up ph
    refine .inr (.inr ⟨by omega,.inl ?_⟩)
    rw [coord,if_pos rfl,radiusAt,if_pos rfl]
    change Near _ (w.phase i (n-a-k)) _ _
    rw [w.phase_sub i kl]
    rw [mul_zero] at ph
    have g := angle.sub ph
    rw [sub_zero] at g
    exact g.mono (by linarith [w.P.radius_pos i])
  · apply w.pattern_count (t := hub m) win ha ts le hx e b s hr ru d many (.inr rfl)
    intro k kl up ph
    refine .inr (.inr ⟨by omega,.inr ?_⟩)
    rw [coord,if_pos rfl]
    change Near _ (w.phase i (n-a-k)) _ _
    rw [w.phase_sub i kl]
    have g := angle.sub ph
    have h := w.P.hm
    have eq : peak m - ((m-1:ℕ):ℝ)*hub m = hub m := by
      rw [peak,Nat.cast_sub (by omega),Nat.cast_one]
      ring
    rw [eq] at g
    exact g.mono (by linarith)

end World

end
end RichBasis.Wide
