import RichBasis.Wide.Set
import RichBasis.Wide.Counting
import RichBasis.Wide.Boxes
import RichBasis.Powers.CountArms

/-!
# Counting in the ordinary ranges
-/

namespace RichBasis.Wide

open Finset Filter Powers
noncomputable section
variable {m : ℕ}

open Size
open scoped Classical

namespace World
variable (w : World m)

variable {n i a q M : ℕ} {u : Key m} {X : Label m} {ε t : ℝ}

def Fit (i n : ℕ) (X : Label m) (j : Fin m) (x : ℕ) : Prop :=
  w.s.V i ≤ x ∧ x ≤ n ∧ (Free X j ∨ w.OpenAt i j x)

theorem FitMem (win : w.s.Window i n) (hx : Core X) {x : ℕ} {j : Fin m}
    (e : tag m x = axis X j) (fit : w.Fit i n X j x) : x ∈ w.A := by
  have hp := (w.s.vpos i).trans_le fit.1
  refine Layout.put_arm hx hp e (fun b c => ?_)
  exact w.stripe_local fit.1 (fit.2.1.trans win.2.le)
    (fit.2.2.resolve_left (fun h => h ⟨b,c⟩))

theorem arm_count (win : w.s.Window i n) (ha : a ∈ w.A) (ts : tag m a = post u)
    (le : a ≤ n) (hx : Core X) (e : stamp m m (n-a) = X)
    (p : Fin m) (b : ℕ) (d : Dense m M (w.θ i) ε) (many : M*q ≤ width m n)
    (free : ∀ j, j ≠ p → ∀ x, b < x → x ≤ b+width m n →
      Near (turn m) (wave (w.θ i) x) t ε → w.Fit i n X j x)
    (pivot : ∀ k, (m-1)*(b+1) ≤ k → k ≤ (m-1)*(b+width m n) →
      Near (turn m) (wave (w.θ i) k) ((m-1:ℕ)*t) ((m-1:ℕ)*ε) →
      k ≤ n-a ∧ w.Fit i n X p (n-a-k)) :
    Family w.A m n q a := by
  apply count_slots (b := b) (t₀ := t) w.P.hm (axis X) p ha le (axis_inj hx)
    (fun j => by rw [ts]; exact arm_not_special w.P.hm (axis_arm hx j) (.inl u))
    ((sum_axes hx).trans e.symm) d many
  · intro j hj x l r eq g
    exact w.FitMem win hx eq (free _ hj _ l r g)
  · intro k l r g
    obtain ⟨le',h⟩ := pivot k l r g
    exact ⟨le',fun lab => w.FitMem win hx lab h⟩

theorem outside_count (win : w.s.Window i n) (ha : a ∈ w.A) (ts : tag m a = post u)
    (small : a ≤ 2*w.s.V i) (hx : Core X) (e : stamp m m (n-a) = X)
    (many : w.M*q ≤ width m n)
    (out : 100*(m+1)*w.s.N i < n ∨ n-a + 200*(m*w.s.U i) ≤ w.s.N i) :
    Family w.A m n q a := by
  have box := w.s.self_box win small
  have vt := w.s.vpos i
  have le := (w.s.card_start win small).1
  have bound (j x) (lo : n ≤ 5*(m*x)) (hi : x ≤ n) (mx : m*x ≤ n-a+m*width m n) :
      w.Fit i n X j x := by
    refine ⟨w.s.box_lower win lo,hi,.inr ?_⟩
    rcases lt_or_ge (100*(m+1)*w.s.N i) n with far|near
    · exact .inr (.inl (w.s.far_high far lo))
    have t := out.resolve_left (not_lt.mpr near)
    have t1 : width m n ≤ w.s.V i := w.s.local_width near
    have t2 := Nat.mul_le_mul_left m t1
    have t3 := Nat.mul_le_mul_left m
      (show w.s.V i ≤ w.s.U i by have := w.s.vu i; omega)
    exact .inl (by omega)
  apply w.arm_count (t := 0) win ha ts le hx e w.pivot ((n-a)/m) (w.wide_dense i) many
  · intro j _ x l r _
    obtain ⟨a,b,c⟩ := box.free l r
    exact bound j x a b c
  · intro k l r _
    obtain ⟨a,b,c,d⟩ := box.pivot l r
    exact ⟨a,bound _ _ b c (by omega)⟩

theorem high_count (win : w.s.Window i n) (ha : a ∈ w.A) (ts : tag m a = post u)
    (small : a ≤ 2*w.s.V i) (hx : Core X) (e : stamp m m (n-a) = X)
    (many : w.M*q ≤ width m n)
    (near : n ≤ 100*(m+1)*w.s.N i)
    (p : Fin m) (good : w.s.N i+12*w.s.U i ≤ n-a ∨ Free X p) :
    Family w.A m n q a := by
  have le := (w.s.card_start win small).1
  have tw : width m n ≤ w.s.V i := w.s.local_width near
  have u := w.s.ueq i
  have ud := w.s.un i
  have v := w.s.vpos i
  have ns := win.1
  apply w.arm_count (t := 0) win ha ts le hx e p (w.s.V i) (w.wide_dense i) many
  · intro j _ x l r _
    have ux := Nat.mul_le_mul_left m r
    rw [Nat.mul_add] at ux
    have tw' := Nat.mul_le_mul_left m tw
    have := w.s.geq i
    have := w.s.gd i
    have := w.s.dn i
    exact ⟨l.le,by omega,.inr (.inl (by omega))⟩
  · intro k _ r _
    have b := r.trans ((Nat.mul_le_mul_right _ (show m-1 ≤ m by omega)).trans
      (Nat.mul_le_mul_left m (Nat.add_le_add_left tw (w.s.V i))))
    rw [Nat.mul_add] at b
    refine ⟨by omega,by omega,by omega,?_⟩
    rcases good with h|h
    · exact .inr (.inr (.inl (by omega)))
    · exact .inl h

end World

end
end RichBasis.Wide
