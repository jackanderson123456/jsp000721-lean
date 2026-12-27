import RichBasis.Threshold.Spectrum

/-!
# Uniform control under a random multiplier
-/

namespace RichBasis.Threshold

open Finset ComplexConjugate
noncomputable section

open scoped Classical

variable {I X : Type*} [Fintype I] [DecidableEq I]
  {s : Finset X} {J : Finset I} {L p : ℕ} [NeZero p]

def hits (J : Finset I) (σ : ℝ) (c : ℂ) (a : ZMod p) (F : X → I → ℤ)
    (x : X) : Prop := ∀ i ∈ J, ‖wave a (F x i) - c‖ < σ

def factor (d L : ℕ) : ℝ := 4 * budget d L
def cost (d L : ℕ) : ℝ := 4 * (budget d L)^3

theorem factor_ge {d : ℕ} (hl : 1 ≤ L) : 1 ≤ factor d L := by
  have h : (1:ℝ) ≤ budget d L :=
    one_le_pow₀ (one_le_pow₀ (by exact_mod_cast hl))
  unfold factor
  linarith

theorem cost_pos {d : ℕ} (hl : 1 ≤ L) : 0 < cost d L := by
  have h := budget_pos (d := d) hl
  unfold cost
  positivity

theorem from_mixing {F : X → I → ℤ} {a : ZMod p}
    {c : ℂ} {σ : ℝ} (hc : ‖c‖ = 1) (hs : 0 < σ) (hl : 1 ≤ L)
    (large : 8 * (2/σ)^2 * Fintype.card I ≤ (L:ℝ))
    (mix : mixed s (fun x i => phase a c (F x i)) J L) :
    (s.card:ℝ) ≤ factor (Fintype.card I) L * ((s.filter (hits J σ c a F)).card : ℝ) := by
  have h := box_count hl (fun x i => phase_unit hc a (F x i)) mix hs large
  simpa only [box,phase_distance hc,factor,hits] using h

theorem few_misses {F : X → I → ℤ} {D : ℝ} (hd : 0 ≤ D)
    (sp : Spread s F J L p D) {c : ℂ} {σ : ℝ}
    (hc : ‖c‖ = 1) (hs : 0 < σ) (hl : 1 ≤ L)
    (large : 8 * (2/σ)^2 * Fintype.card I ≤ (L:ℝ)) :
    (((univ : Finset (ZMod p)).filter fun a =>
      factor (Fintype.card I) L * ((s.filter (hits J σ c a F)).card : ℝ) <
      s.card).card : ℝ) * s.card ≤ cost (Fintype.card I) L * D * p := by
  let d := Fintype.card I
  let b := budget d L
  let r := (s.card:ℝ)/(2*b)
  let U := (univ : Finset (ZMod p)).filter fun a =>
    factor d L * ((s.filter (hits J σ c a F)).card : ℝ) < s.card
  let bad := fun e : (I → ℕ) × (I → ℕ) =>
    (univ : Finset (ZMod p)).filter fun a =>
      r ≤ ‖∑ x ∈ s, wave a (difference F e.1 e.2 x)‖
  have bp : 0 < b := budget_pos hl
  have rp : 0 ≤ r := div_nonneg (by positivity) (by positivity)
  have sub : U ⊆ (probes J L).biUnion bad := by
    intro a ha
    by_contra h
    have ok : ∀ e ∈ probes J L,
        ‖∑ x ∈ s, wave a (difference F e.1 e.2 x)‖ ≤ r := by
      intro e he
      by_contra! f
      exact h (mem_biUnion.mpr ⟨e,he,mem_filter.mpr ⟨mem_univ _,f.le⟩⟩)
    have m := mixing hc a F hl ok
    exact (not_lt_of_ge (from_mixing hc hs hl large m)) (mem_filter.mp ha).2
  have h : (U.card:ℝ) * r^2 ≤ b * (s.card * (D*p)) := by
    calc
      _ ≤ (↑(∑ e ∈ probes J L, (bad e).card) : ℝ) * r^2 :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card sub).trans
          (card_biUnion_le (s := probes J L) (t := bad)))) (sq_nonneg _)
      _ = ∑ e ∈ probes J L, ((bad e).card : ℝ) * r^2 := by rw [Nat.cast_sum,sum_mul]
      _ ≤ ∑ _ ∈ probes J L, (s.card:ℝ) * (D*p) := by
        apply sum_le_sum
        intro e he
        exact few_large s _ (sp.small e he) (sp.fibers e he) r rp
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (probes_card hl) (by positivity)
  change (U.card:ℝ) * s.card ≤ 4 * b^3 * D * p
  by_cases non : s.card = 0
  · rw [non,Nat.cast_zero,mul_zero]
    positivity
  have sn : (0:ℝ) < s.card := by exact_mod_cast Nat.pos_of_ne_zero non
  apply le_of_mul_le_mul_right _ sn
  calc
    _ = (U.card:ℝ) * r^2 * (2*b)^2 := by unfold r; field_simp
    _ ≤ b * (s.card * (D*p)) * (2*b)^2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = _ := by ring

end
end RichBasis.Threshold
