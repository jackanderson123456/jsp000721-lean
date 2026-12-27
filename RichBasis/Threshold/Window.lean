import RichBasis.Threshold.Phase

/-!
# A finite box estimate

Use the square of an unnormalised geometric sum. One factor is small
away from the desired arc, so the contribution from outside the box is
bounded using the same products with one fewer factor.
-/

namespace RichBasis.Threshold

open Finset ComplexConjugate
noncomputable section

variable {I X : Type*} [Fintype I] [DecidableEq I]

def window (L : ℕ) (z : ℂ) : ℝ := ‖∑ k ∈ range L, z^k‖ ^ 2

theorem window_nonneg (L : ℕ) (z : ℂ) : 0 ≤ window L z := sq_nonneg _

theorem window_le (L : ℕ) {z : ℂ} (hz : ‖z‖ = 1) : window L z ≤ (L:ℝ)^2 := by
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  apply le_trans (norm_sum_le _ _)
  simp [norm_pow,hz]

theorem window_far (L : ℕ) {z : ℂ} (hz : ‖z‖ = 1)
    {σ : ℝ} (pos : 0 < σ) (far : σ ≤ ‖z-1‖) :
    window L z ≤ (2/σ)^2 := by
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  rw [le_div_iff₀ pos]
  calc
    _ ≤ ‖∑ k ∈ range L, z^k‖ * ‖z-1‖ :=
      mul_le_mul_of_nonneg_left far (norm_nonneg _)
    _ = ‖z^L-1‖ := by rw [← norm_mul,geom_sum_mul]
    _ ≤ ‖z^L‖+‖(1:ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow,hz,norm_one,one_pow]; norm_num

def weight (L : ℕ) (J : Finset I) (z : I → ℂ) : ℝ :=
  ∏ i ∈ J, window L (z i)

omit [Fintype I] [DecidableEq I] in
theorem weight_nonneg {L : ℕ} {J : Finset I} {z : I → ℂ} :
    0 ≤ weight L J z := prod_nonneg fun _ _ => window_nonneg _ _

omit [DecidableEq I] in
theorem weight_le {L : ℕ} (hl : 1 ≤ L) (J : Finset I) {z : I → ℂ}
    (hz : ∀ i, ‖z i‖ = 1) : weight L J z ≤ ((L : ℝ) ^ Fintype.card I)^2 := by
  calc
    _ ≤ ∏ _i ∈ J, (L:ℝ)^2 :=
      prod_le_prod (fun _ _ => window_nonneg _ _) (fun i _ => window_le _ (hz i))
    _ = ((L:ℝ)^J.card)^2 := by rw [prod_const,← pow_mul,mul_comm, pow_mul]
    _ ≤ _ := pow_le_pow_left₀ (by positivity)
      (pow_le_pow_right₀ (by exact_mod_cast hl) (card_le_univ J)) 2

def box (J : Finset I) (σ : ℝ) (z : I → ℂ) : Prop := ∀ i ∈ J, ‖z i-1‖ < σ

theorem pointwise_bound {L : ℕ} (hl : 1 ≤ L) (J : Finset I)
    {z : I → ℂ} (hz : ∀ i, ‖z i‖ = 1) {σ : ℝ} (pos : 0 < σ) [Decidable (box J σ z)] :
    weight L J z ≤ (if box J σ z then ((L : ℝ)^Fintype.card I)^2 else 0) +
      (2/σ)^2 * ∑ i ∈ J, weight L (J.erase i) z := by
  split_ifs with h
  · exact le_add_of_le_of_nonneg (weight_le hl J hz)
      (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => weight_nonneg))
  · unfold box at h
    push Not at h
    obtain ⟨i,hi,e⟩ := h
    rw [zero_add]
    calc
      _ = window L (z i) * weight L (J.erase i) z :=
        (mul_prod_erase J (fun i => window L (z i)) hi).symm
      _ ≤ _ := mul_le_mul (window_far L (hz i) pos e)
        (single_le_sum (f := fun i => weight L (J.erase i) z) (fun _ _ => weight_nonneg) hi)
        weight_nonneg (sq_nonneg _)

/-- Frequencies outside J are set to zero. -/
def words (J : Finset I) (L : ℕ) : Finset (I → ℕ) :=
  Fintype.piFinset fun i => if i ∈ J then range L else {0}

theorem words_card (J : Finset I) (L : ℕ) : (words J L).card = L^J.card := by
  rw [words,Fintype.card_piFinset]
  simp only [apply_ite Finset.card,card_range,card_singleton]
  rw [Fintype.prod_extend_by_one,prod_const]

theorem mem_words {J : Finset I} {L : ℕ} {f : I → ℕ} :
    f ∈ words J L ↔ (∀ i ∈ J, f i < L) ∧ (∀ i ∉ J, f i = 0) := by
  rw [words,Fintype.mem_piFinset]
  constructor
  · intro h
    exact ⟨fun i hi => by simpa [hi] using h i,fun i hi => by simpa [hi] using h i⟩
  · intro h i
    split_ifs with hi
    · exact mem_range.mpr (h.1 _ hi)
    · exact mem_singleton.mpr (h.2 _ hi)

def monomial (z : I → ℂ) (f : I → ℕ) := ∏ i, z i ^ f i

theorem window_identity (J : Finset I) (L : ℕ) (z : I → ℂ) :
    (weight L J z : ℂ) =
      ∑ f ∈ words J L, ∑ g ∈ words J L, monomial z f * conj (monomial z g) := by
  have h : ∏ i ∈ J, (∑ k ∈ range L, z i ^ k) = ∑ f ∈ words J L, monomial z f := by
    unfold words monomial
    rw [← prod_univ_sum (fun i => if i ∈ J then range L else {0})
      (fun i k => z i ^ k),← Fintype.prod_extend_by_one]
    apply prod_congr rfl
    intro i _
    split_ifs <;> simp
  have hw : weight L J z = ‖∏ i ∈ J, (∑ k ∈ range L, z i ^ k)‖ ^ 2 := by
    rw [norm_prod,← prod_pow]
    rfl
  rw [hw,h,Complex.ofReal_pow,← Complex.mul_conj',map_sum,sum_mul]
  simp_rw [mul_sum]

end
end RichBasis.Threshold
