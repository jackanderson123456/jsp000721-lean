import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Second moments for a finite family of integral frequencies

A single random multiplier is used for all entries of a tuple. No
independence between entries is assumed.
-/

namespace RichBasis.Threshold

open Finset ComplexConjugate
noncomputable section

variable {p : ℕ} [NeZero p]

def wave (a : ZMod p) (t : ℤ) : ℂ := ZMod.stdAddChar ((t : ZMod p)*a)

@[simp] theorem norm_wave (a : ZMod p) (t : ℤ) : ‖wave a t‖ = 1 :=
  Circle.norm_coe _

@[simp] theorem wave_zero (a : ZMod p) : wave a 0 = 1 := by
  simp [wave,AddChar.map_zero_eq_one]

theorem wave_add (a : ZMod p) (s t : ℤ) :
    wave a (s+t) = wave a s * wave a t := by
  simp only [wave,Int.cast_add,add_mul,AddChar.map_add_eq_mul]

theorem wave_nat (a : ZMod p) (t : ℤ) (k : ℕ) :
    wave a (k*t) = wave a t ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul,wave_add,ih,pow_succ]

theorem wave_sum {ι : Type*} (s : Finset ι) (a : ZMod p) (f : ι → ℤ) :
    wave a (∑ i ∈ s, f i) = ∏ i ∈ s, wave a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,wave_add,ih]

theorem wave_prod (a : ZMod p) (s t : ℤ) :
    wave a s * conj (wave a t) = wave a (s-t) := by
  have one : wave a t * conj (wave a t) = 1 := by
    rw [Complex.mul_conj',norm_wave]; simp
  calc
    _ = (wave a (s-t) * wave a t) * conj (wave a t) := by rw [← wave_add,sub_add_cancel]
    _ = _ := by rw [mul_assoc,one,mul_one]

theorem orthogonal {t : ℤ} (small : t.natAbs < p) :
    (∑ a : ZMod p, wave a t) = if t = 0 then (p : ℂ) else 0 := by
  split_ifs with e
  · simp [e,ZMod.card]
  have n : (t : ZMod p) ≠ 0 := by
    intro h
    have d : (p:ℤ) ∣ t := (ZMod.intCast_zmod_eq_zero_iff_dvd t p).mp h
    by_cases e' : 0 < t
    · have le := Int.le_of_dvd e' d
      omega
    · have le := Int.le_of_dvd (by omega : 0 < -t) (dvd_neg.mpr d)
      omega
  exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p n)

theorem square_expansion {X : Type*} (s : Finset X) (f : X → ℤ) (a : ZMod p) :
    ((‖∑ x ∈ s, wave a (f x)‖ ^ 2 : ℝ) : ℂ) =
      ∑ x ∈ s, ∑ y ∈ s, wave a (f x - f y) := by
  rw [Complex.ofReal_pow,← Complex.mul_conj',map_sum,sum_mul]
  simp_rw [mul_sum,wave_prod]

theorem second_moment {X : Type*} (s : Finset X) (f : X → ℤ)
    (small : ∀ x ∈ s, ∀ y ∈ s, (f x-f y).natAbs < p) :
    ∑ a : ZMod p, ‖∑ x ∈ s, wave a (f x)‖ ^ 2 =
      ∑ x ∈ s, (((s.filter fun y => f y = f x).card : ℝ)*p) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_sum]
  simp_rw [square_expansion]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  rw [sum_comm,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_natCast,
    ← nsmul_eq_mul,← sum_const,Finset.sum_filter]
  apply sum_congr rfl
  intro y hy
  rw [orthogonal (small x hx y hy)]
  simp only [sub_eq_zero,eq_comm (a := f x)]

theorem few_large {X : Type*} (s : Finset X) (f : X → ℤ)
    (small : ∀ x ∈ s, ∀ y ∈ s, (f x-f y).natAbs < p)
    {D : ℝ} (fib : ∀ x ∈ s, ((s.filter fun y => f y = f x).card : ℝ) ≤ D)
    (R : ℝ) (pos : 0 ≤ R) :
    (((univ : Finset (ZMod p)).filter fun a =>
      R ≤ ‖∑ x ∈ s, wave a (f x)‖).card : ℝ) * R^2 ≤ s.card * (D*p) := by
  classical
  let bad := (univ : Finset (ZMod p)).filter fun a =>
    R ≤ ‖∑ x ∈ s, wave a (f x)‖
  calc
    _ = ∑ _a ∈ bad, R^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ a ∈ bad, ‖∑ x ∈ s, wave a (f x)‖^2 :=
      sum_le_sum (fun a ha => pow_le_pow_left₀ pos (mem_filter.mp ha).2 2)
    _ ≤ ∑ a : ZMod p, ‖∑ x ∈ s, wave a (f x)‖^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ = _ := second_moment s f small
    _ ≤ ∑ _x ∈ s, D*p := sum_le_sum (fun x hx =>
      mul_le_mul_of_nonneg_right (fib x hx) (by positivity))
    _ = _ := by rw [sum_const,nsmul_eq_mul]

end
end RichBasis.Threshold
