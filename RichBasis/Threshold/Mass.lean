import RichBasis.Threshold.Window

/-!
# From exponential sums to a positive proportion in a box
-/

namespace RichBasis.Threshold

open Finset ComplexConjugate
noncomputable section

open scoped Classical

variable {I X : Type*} [Fintype I] [DecidableEq I]

def budget (d L : ℕ) : ℝ := ((L:ℝ)^d)^2

theorem budget_pos {d L : ℕ} (hl : 1 ≤ L) : 0 < budget d L := by
  unfold budget
  have h : 0 < L := hl
  positivity

def mixed (s : Finset X) (z : X → I → ℂ) (J : Finset I) (L : ℕ) : Prop :=
  ∀ K ⊆ J, ∀ f ∈ words K L, ∀ g ∈ words K L, f ≠ g →
    ‖∑ x ∈ s, monomial (z x) f * conj (monomial (z x) g)‖ ≤
      (s.card : ℝ)/(2 * budget (Fintype.card I) L)

def mass (s : Finset X) (z : X → I → ℂ) (J : Finset I) (L : ℕ) : ℝ :=
  ∑ x ∈ s, weight L J (z x)

theorem mass_error {s : Finset X} {z : X → I → ℂ} {J K : Finset I} {L : ℕ}
    (hl : 1 ≤ L) (unit : ∀ x, ∀ i, ‖z x i‖ = 1) (mix : mixed s z J L)
    (sub : K ⊆ J) :
    |mass s z K L - (L:ℝ)^K.card * s.card| ≤ (s.card : ℝ)/2 := by
  let U := words K L
  let F := fun f g => (∑ x ∈ s, monomial (z x) f * conj (monomial (z x) g)) -
    (if f = g then (s.card : ℂ) else 0)
  have entry : ∀ f ∈ U, ∀ g ∈ U, ‖F f g‖ ≤
      (s.card:ℝ)/(2 * budget (Fintype.card I) L) := by
    intro f hf g hg
    by_cases h : f = g
    · subst g
      have eq (x : X) : ‖monomial (z x) f‖ = 1 := by
        simp [monomial,norm_prod,norm_pow,unit]
      simp [F, Complex.mul_conj',eq]
      have := budget_pos (d := Fintype.card I) hl
      positivity
    · simpa only [F,if_neg h,sub_zero] using mix K sub f hf g hg h
  have form : ((mass s z K L - (L:ℝ)^K.card * s.card : ℝ) : ℂ) =
      ∑ f ∈ U, ∑ g ∈ U, F f g := by
    have a : (mass s z K L : ℂ) =
        ∑ f ∈ U, ∑ g ∈ U, ∑ x ∈ s, monomial (z x) f * conj (monomial (z x) g) := by
      unfold mass
      rw [Complex.ofReal_sum]
      simp_rw [window_identity]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    have b : ∑ f ∈ U, ∑ g ∈ U, (if f = g then (s.card:ℂ) else 0) =
        (L:ℂ)^K.card * s.card := by
      calc
        _ = ∑ _ ∈ U, (s.card:ℂ) :=
          sum_congr rfl fun f hf => by simp [hf]
        _ = _ := by rw [sum_const,nsmul_eq_mul,show U.card = L^K.card from words_card K L,
            Nat.cast_pow]
    simp only [F,sum_sub_distrib,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow,
      Complex.ofReal_natCast,a,b]
  rw [← Real.norm_eq_abs,← Complex.norm_real,form]
  calc
    _ ≤ ∑ f ∈ U, ∑ g ∈ U, ‖F f g‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ _ ∈ U, ∑ _ ∈ U, (s.card:ℝ)/(2 * budget (Fintype.card I) L) :=
      sum_le_sum fun f hf => sum_le_sum (entry f hf)
    _ = (U.card:ℝ)^2 * ((s.card:ℝ)/(2 * budget (Fintype.card I) L)) := by
      simp only [sum_const,nsmul_eq_mul]; ring
    _ ≤ budget (Fintype.card I) L * ((s.card:ℝ)/(2 * budget (Fintype.card I) L)) := by
      apply mul_le_mul_of_nonneg_right
      · unfold budget
        rw [show U.card = L^K.card from words_card K L,Nat.cast_pow]
        exact pow_le_pow_left₀ (by positivity)
          (pow_le_pow_right₀ (by exact_mod_cast hl) (card_le_univ K)) 2
      · have := budget_pos (d := Fintype.card I) hl
        positivity
    _ = _ := by
      have hp := budget_pos (d := Fintype.card I) hl
      field_simp

theorem mass_bounds {s : Finset X} {z : X → I → ℂ} {J K : Finset I} {L : ℕ}
    (hl : 1 ≤ L) (unit : ∀ x, ∀ i, ‖z x i‖ = 1) (mix : mixed s z J L)
    (sub : K ⊆ J) :
    (L:ℝ)^K.card * s.card / 2 ≤ mass s z K L ∧
      mass s z K L ≤ 2 * ((L:ℝ)^K.card * s.card) := by
  have h := abs_le.mp (mass_error hl unit mix sub)
  have b : (s.card:ℝ) ≤ (L:ℝ)^K.card * s.card :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by exact_mod_cast hl))
  constructor <;> linarith

end
end RichBasis.Threshold
