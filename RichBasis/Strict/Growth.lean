import RichBasis.Strict.Tune
import RichBasis.Strict.Tilt

/-!
# From variable degree parameters to a fixed subpower condition
-/

namespace RichBasis.Strict

open Finset Threshold
noncomputable section
open scoped Classical


open Real Filter
variable {h D X K : ℕ}

def index (h : ℕ) := h*(h+2)-1

theorem count_span (hd : 1 ≤ D) (eq : X^h = D^(h+2)) :
    span h D ≤ 2*X^h := by
  have a : 1 ≤ D^(h+1) := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
  rw [span,eq,pow_succ D (h+1),← mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem height_bound (hh : 2 ≤ h) (hd : 1 ≤ D) (eq : X^h = D^(h+2)) :
    let N := K*X^(h-1)
    let U := 2^(N^h)
    U * tower U D h ≤ 2^((2*K^h)*D^(index h)) := by
  intro N U
  have p : 1 ≤ D^(h+1) := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
  have y : (h+2)*(h-1)+(h+1) = index h := by
    have e : h-1+1 = h := by omega
    rw [index]
    have t := congrArg (fun v => (h+2)*v) e
    rw [Nat.mul_add,mul_one,Nat.mul_comm (h+2) h] at t
    omega
  have n : N^h = K^h * D^((h+2)*(h-1)) := by
    unfold N
    rw [mul_pow,← pow_mul,Nat.mul_comm (h-1) h,pow_mul,eq,← pow_mul]
  rw [tower,← pow_succ',show U = (2:ℕ)^(N^h) from rfl,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [n,← y,pow_add D ((h+2)*(h-1)) (h+1)]
  calc
    _ ≤ (K^h * D^((h+2)*(h-1))) * (2*D^(h+1)) :=
      Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

theorem scales_for_slow_growth (hh : 2 ≤ h) :
    ∃ W : ℕ, 1 ≤ W ∧ ∀ J : ℕ, ∃ D U k H : ℕ, ∃ C : Arc h,
      1 ≤ D ∧ J ≤ U ∧ Tuning C (TestMode h) (span h D) U k H ∧
        U*tower U D h ≤ 2^(W*D^(index h)) := by
  obtain ⟨C⟩ := arc_exists h (by omega)
  obtain ⟨K,p,t⟩ := choose_cost hh C (TestMode h)
  have kp : 0 < K := by omega
  refine ⟨2*K^h,Nat.succ_le_of_lt (by positivity),?_⟩
  intro J
  let b := J+1
  let X := b^(h+2)
  let D := b^h
  have bp : 1 ≤ b := by unfold b; omega
  have xl : b ≤ X := Nat.le_self_pow (by omega) _
  have dl : 1 ≤ D := bp.trans (Nat.le_self_pow (by omega) _)
  have e : X^h = D^(h+2) := by unfold X D; rw [← pow_mul,← pow_mul,Nat.mul_comm]
  let N := K*X^(h-1)
  have n : X ≤ N := (Nat.le_self_pow (by omega : h-1 ≠ 0) X).trans
    (Nat.le_mul_of_pos_left _ (by omega))
  obtain ⟨l,k,H,T⟩ := t X (bp.trans xl) _ (count_span dl e)
  exact ⟨D,2^(N^h),k,H,C,dl,(Nat.le_succ J).trans (xl.trans (n.trans l)),T,height_bound hh dl e⟩

theorem subpower_feasible (hh : 2 ≤ h) :
    ∃ W : ℕ, 1 ≤ W ∧ ∀ A : Set ℕ,
      (∀ᶠ n : ℕ in atTop, ((n:ℝ)+1)^(h-2) *
        exp (7*W * (log n)^(fraction (index h))) ≤ ((allReps A h n).card:ℝ)) →
      Feasible A h := by
  obtain ⟨W,p,f⟩ := scales_for_slow_growth hh
  refine ⟨W,p,?_⟩
  intro A g J
  obtain ⟨r,a⟩ := eventually_atTop.mp g
  obtain ⟨D,U,k,H,C,d,b,t,c⟩ := f (J+r)
  exact ⟨D,U,k,H,C,d,by omega,t,truncated_supply p a (by omega) c⟩

end
end RichBasis.Strict
