import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An averaging principle with two exponential weights

One weight detects too many failed steps. The other detects too few
successful trials. The counts may be dependent.
-/

namespace RichBasis.Threshold

open Finset
open scoped Classical
noncomputable section

variable {Ω : Type} [Fintype Ω]

def gain (C : ℝ) := 1 + 1/(2*C)

theorem gain_gt {C : ℝ} (c : 0 < C) : 1 < gain C := by
  unfold gain
  exact lt_add_of_pos_right _ (by positivity)

theorem sum_choice (P : Ω → Prop) (x y : ℝ) :
    ∑ a, (if P a then x else y) =
      (Fintype.card Ω:ℝ)*y + ((univ.filter P).card:ℝ)*(x-y) := by
  calc
    _ = ∑ a, (y + if P a then x-y else 0) := by
      apply sum_congr rfl
      intro a _
      split_ifs <;> ring
    _ = _ := by rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,
        nsmul_eq_mul,card_univ]

theorem penalty_step {B : ℝ} (b : 1 ≤ B) {P : Ω → Prop}
    (rare : ((univ.filter P).card:ℝ)*B ≤ Fintype.card Ω) (l j : ℕ) :
    (∑ a, B^(if P a then l+1 else l)/(2:ℝ)^(j+1)) ≤
      (Fintype.card Ω:ℝ) * (B^l/2^j) := by
  have hb : 0 < B := by linarith
  simp only [pow_ite,ite_div]
  rw [sum_choice]
  let m : ℝ := (univ.filter P).card
  have aux : (Fintype.card Ω:ℝ) + m * (B-1) ≤ Fintype.card Ω * 2 := by
    have mn : 0 ≤ m := Nat.cast_nonneg _
    change m * B ≤ _ at rare
    linarith
  calc
    _ = ((Fintype.card Ω:ℝ) + m * (B-1)) * (B^l/2^(j+1)) := by
      unfold m
      rw [pow_succ B]; ring
    _ ≤ ((Fintype.card Ω:ℝ)*2) * (B^l/2^(j+1)) :=
      mul_le_mul_of_nonneg_right aux (by positivity)
    _ = _ := by rw [pow_succ]; ring

theorem gain_step {C : ℝ} (c : 1 ≤ C) {P : Ω → Prop}
    (many : (Fintype.card Ω:ℝ) ≤ C * (univ.filter P).card) (g j : ℕ) :
    (∑ a, gain C ^ (j+1) / (2:ℝ) ^ (if P a then g+1 else g)) ≤
      (Fintype.card Ω:ℝ) * (gain C^j/2^g) := by
  have cp : 0 < C := by linarith
  have gp : 0 < gain C := lt_trans (by norm_num) (gain_gt cp)
  simp only [pow_ite,div_ite]
  rw [sum_choice]
  let m : ℝ := (univ.filter P).card
  have aux : ((Fintype.card Ω:ℝ) - m/2)*gain C ≤ Fintype.card Ω := by
    have mn : 0 ≤ m := Nat.cast_nonneg _
    change _ ≤ C*m at many
    unfold gain
    field_simp
    linarith
  calc
    _ = ((Fintype.card Ω:ℝ) - m/2)*gain C * (gain C^j/2^g) := by
      unfold m
      rw [pow_succ (gain C),pow_succ (2:ℝ)]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right aux (by positivity)

theorem good_choice [Nonempty Ω] {N : Type} (V : Finset N) (f : Ω → N → ℝ)
    (b : N → ℝ) (hav : ∀ n ∈ V, ∑ a, f a n ≤ (Fintype.card Ω:ℝ)*b n) :
    ∃ a, ∑ n ∈ V, f a n ≤ ∑ n ∈ V, b n := by
  by_contra! e
  have s := sum_lt_sum_of_nonempty (univ_nonempty (α := Ω))
    (fun a _ => e a)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_comm (f := f)] at s
  apply not_le_of_gt s
  rw [mul_sum]
  exact sum_le_sum hav

end
end RichBasis.Threshold
