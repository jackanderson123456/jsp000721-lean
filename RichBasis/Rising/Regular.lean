import RichBasis.Rising.Palette

/-!
# Computing phases for the two ordinary types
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

variable {i : ℕ} {p : Tip} {q : P.Cell} {v : ℕ} {b : P.Index}

theorem nominal (h : i ≤ b.1+1) :
    P.sideTone i b = normal (P.color b.2.1) := by
  obtain ⟨x,y⟩ := P.late_side h
  rw [sideTone,if_neg x,if_neg y]

theorem neutral_late (h : i ≤ b.1+1) :
    P.neutral i b = tone m (normal (P.color b.2.1)) := by
  rw [neutral,if_neg (P.late_side h).1,add_zero,P.nominal h]

theorem on_pin (e : P.active i = pinKey m) (h : P.ordinary q)
    (f : q.1.1 ≠ i) :
    P.ideal i q = P.neutral i (P.indexOf q) + P.carry i q.1 := by
  erw [ideal,baseAngle,if_neg f,e,if_neg (not_or.mpr ⟨h.2,h.2⟩)]

theorem mate_tone (e : P.active i = pinKey m) (h : P.ordinary q)
    (r : tipOK m p) (l : P.topAge p q ≤ i) (v : ℕ) :
    P.ideal i (P.mate p q,v) = tone m (P.sideTone i (P.indexOf (P.mate p q,v))) := by
  have lt : P.topAge p q-1 ≠ i := by have := r.1; unfold topAge at *; omega
  have k : P.keyOf (P.mate p q) ≠ pinKey m := h.2
  erw [ideal,baseAngle,if_neg lt,e,if_neg (not_or.mpr ⟨k,k⟩)]
  change P.neutral i (P.indexOf (P.mate p q,v)) + 0 = _
  rw [add_zero,neutral]
  have z : P.reset (P.indexOf (P.mate p q,v)).2.1 = 0 := rfl
  rw [z,ite_self,add_zero]

/-- A fresh stock either has the nominal angle, or uses the safe type. -/
theorem fresh_angle {t : P.Stem} (e : P.active i = pinKey m)
    (h : P.owner t ≠ pinKey m) :
    P.here i t = tone m (normal (P.color t)) ∨
      (P.color t = P.goodType (P.here i t) ∧ ∃ z, t = .inr z) := by
  rcases t with (u|g) | ⟨⟨u,b⟩,_|l⟩
  · left
    rw [here,e,if_neg (not_or.mpr ⟨h,h⟩)] <;> simp
  · exact (h rfl).elim
  · left
    rw [here,e,if_neg (not_or.mpr ⟨h,h⟩)] <;> simp
  · change u ≠ pinKey m at h
    rw [here]
    simp only [itemAngle,e,h,false_or]
    split
    · exact .inr ⟨by assumption,_,rfl⟩
    · exact .inl rfl

theorem regular_angle {x : ℝ} (e : P.active i = pinKey m)
    (h : P.ordinary q) (r : tipOK m p) (l : P.topAge p q ≤ i)
    (c : Candidate m (P.rad false) x)
    (near : Near (turn m) x (P.merged i p q v) P.tol) :
    P.ideal i q = P.neutral i (P.indexOf q) + P.carry i q.1 := by
  by_cases f : q.1.1 = i
  · have late : i ≤ (P.indexOf q).1 + 1 := by change i ≤ q.1.1 + 1; omega
    have eq : P.ideal i q = P.here i q.1.2.1 + P.carry i q.1 := by
      erw [ideal,baseAngle,if_pos f]; rfl
    rw [eq,P.neutral_late late]
    rcases P.fresh_angle (t := q.1.2.1) e h.2 with nom | ⟨good,z,hz⟩
    · rw [nom]; rfl
    have zm : P.carry i q.1 = 0 := by rw [carry,hz]; rfl
    have last : i ≤ (P.indexOf (P.mate p q,v)).1 + 1 := by
      change i ≤ max p.1 q.1.1 - 1 + 1
      omega
    have color : P.color (P.indexOf (P.mate p q,v)).2.1 =
        !P.goodType (P.here i q.1.2.1) := congrArg Bool.not good
    rw [merged,eq,zm,add_zero,P.mate_tone e h r l v,P.nominal last,color] at near
    exact (P.stock_safe (P.tip_tone i p) near c).elim
  · exact P.on_pin e h f

end Design

end
end RichBasis.Rising
