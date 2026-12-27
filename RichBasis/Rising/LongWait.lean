import RichBasis.Rising.Speed

/-!
# Some pin tests must be late
-/

namespace RichBasis.Rising

open Finset Filter Powers
open Wide hiding World Layout Plan Block
open Wide.Size
open scoped Classical
noncomputable section
variable {m : ℕ}

namespace Design
variable (P : Design m)

variable {j i : ℕ}

theorem many_subsets (p : 0 < j) : j^j < (cap m j).choose (j+1) := by
  have e : (j+1) * (j+1) ≤ cap m j + 1 - (j+1) := by
    rw [Nat.le_sub_iff_add_le (by have := (cap_big m j).1; omega)]
    unfold cap; nlinarith
  have q : (j+1)^(j+1) ≤ (cap m j).choose (j+1) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos (j+1))
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    apply le_trans _ (Nat.pow_sub_le_descFactorial _ _)
    apply (Nat.mul_le_mul_right _ (Nat.factorial_le_pow (j+1))).trans
    rw [← mul_pow]
    exact Nat.pow_le_pow_left e _
  apply lt_of_lt_of_le _ q
  have a := Nat.pow_le_pow_left (Nat.le_succ j) j
  rw [pow_succ]
  exact a.trans_lt ((lt_mul_iff_one_lt_right (by positivity)).2 (by omega))

theorem late_pin (p : 0 < j) :
    ∃ i ≥ j^j, ∃ F, P.run i = some (.inr (.inl j),F) := by
  by_contra! fail
  let f := fun i => ((P.run i).map Prod.snd).getD ∅
  have sub : powersetCard (j+1) (range (cap m j)) ⊆ (range (j^j)).image f := by
    intro F hF
    have b : Batch m j F := mem_powersetCard.mp hF
    obtain ⟨i,t⟩ := P.scheduled (a := (.inr (.inl j),F)) ⟨p,b⟩
    have g : i < j^j := by_contra fun r => fail i (le_of_not_gt r) F t
    exact mem_image.mpr ⟨i,mem_range.mpr g,by simp [f,t]⟩
  have l := (card_le_card sub).trans card_image_le
  rw [card_powersetCard,card_range,card_range] at l
  exact (Nat.not_lt.mpr l) (many_subsets p)

end Design

end
end RichBasis.Rising
