import RichBasis.Wide.Schedule
import RichBasis.Wide.Lacunary

/-!
# Indexing the independent offsets
-/

namespace RichBasis.Wide

open Finset Filter Powers
noncomputable section
variable {m : ℕ}

open Size
open scoped Classical

namespace Plan
variable (P : Plan m)

/-- One position per fixed block, then for each stage the moving
offsets and a final position for the scale unit itself. -/
abbrev Slot := P.Fixed ⊕ (ℕ × Option P.Mobile)

def start (i : ℕ) := Fintype.card P.Fixed + i*(Fintype.card P.Mobile+1)

def idx : P.Slot → ℕ
  | .inl v => (Fintype.equivFin P.Fixed v).val
  | .inr (i, some w) => P.start i + (Fintype.equivFin P.Mobile w).val
  | .inr (i, none) => P.start i + Fintype.card P.Mobile

def mark (i : ℕ) := P.idx (.inr (i,none))

theorem before (v : P.Fixed) (i : ℕ) : P.idx (.inl v) < P.start i := by
  have := (Fintype.equivFin P.Fixed v).isLt
  rw [idx,start]
  omega

theorem within (w : P.Mobile) (i : ℕ) :
    P.start i ≤ P.idx (.inr (i,some w)) ∧ P.idx (.inr (i,some w)) < P.mark i := by
  have := (Fintype.equivFin P.Mobile w).isLt
  rw [mark,idx,idx]
  omega

theorem mark_le (i : ℕ) : P.start i ≤ P.mark i := Nat.le_add_right _ _

theorem next {i j : ℕ} (h : i < j) : P.mark i < P.start j := by
  have t := Nat.mul_le_mul_right (Fintype.card P.Mobile+1) (show i+1 ≤ j from h)
  rw [Nat.succ_mul] at t
  rw [mark,idx,start,start]
  omega

theorem mark_mono : StrictMono P.mark := fun _ j h => (P.next h).trans_le (P.mark_le j)

theorem slot_range (i : ℕ) (w : Option P.Mobile) :
    P.start i ≤ P.idx (.inr (i,w)) ∧ P.idx (.inr (i,w)) ≤ P.mark i := by
  cases w with
  | none => exact ⟨P.mark_le _,le_rfl⟩
  | some w => exact ⟨(P.within w i).1,(P.within w i).2.le⟩

theorem idx_inj : Function.Injective P.idx := by
  rintro (v|⟨i,w⟩) (v'|⟨j,w'⟩) e
  · exact congrArg Sum.inl ((Fintype.equivFin _).injective (Fin.ext e))
  · have := P.before v j
    have := (P.slot_range j w').1
    omega
  · have := P.before v' i
    have := (P.slot_range i w).1
    omega
  · have a := P.slot_range i w
    have b := P.slot_range j w'
    rcases lt_trichotomy i j with lt|eq|gt
    · have := P.next lt; omega
    · subst j
      cases w with
      | none =>
        cases w' with
        | none => rfl
        | some w' => exact (ne_of_lt (P.within w' i).2 e.symm).elim
      | some w =>
        cases w' with
        | none => exact (ne_of_lt (P.within w i).2 e).elim
        | some w' =>
          rw [idx,idx] at e
          have q := (Fintype.equivFin P.Mobile).injective (Fin.ext (Nat.add_left_cancel e))
          rw [q]
    · have := P.next gt; omega

def required : P.Slot → Label m
  | .inl v => post v.1
  | .inr (_, some _) => post (pinKey m)
  | .inr (_, none) => post (padKey m)

def phase (i : ℕ) : P.Slot → ℝ
  | .inl (u,v) => P.fixedAngle (P.run i) u v
  | .inr (j,some (g,l)) => P.mobileAngle i j g l
  | .inr (_,none) => 0

structure Offsets (a b ε : ℝ) (R Z : ℕ) where
  val : P.Slot → ℕ
  label : ∀ s, tag m (val s) = P.required s
  pos : ∀ s, Z < val s
  sep : ∀ {s t : P.Slot}, P.idx s < P.idx t → R*val s < val t
  mono : ∀ {s t : P.Slot}, P.idx s < P.idx t → val s < val t
  θ : ℕ → ℝ
  slope : ∀ i, a ≤ θ i ∧ θ i ≤ b
  hit : ∀ i s, P.idx s ≤ P.mark i →
    Near (turn m) (wave (θ i) (val s)) (P.phase i s) ε

theorem offsets_exist {a b ε : ℝ} (ab : a < b) (pe : 0 < ε) (R Z : ℕ) :
    Nonempty (P.Offsets a b ε R Z) := by
  obtain ⟨t⟩ := rapid_exists P.hm ab pe R Z
    (Function.extend P.idx P.required (fun _ => 0))
  choose θ lo hi hit using fun i =>
    t.realize (Function.extend P.idx (P.phase i) (fun _ => 0)) (P.mark i)
  refine ⟨⟨fun s => t.val (P.idx s),?_,fun _ => t.big _,fun h => t.gap _ _ h,
    fun h => t.inc h,θ,fun i => ⟨lo i,hi i⟩,?_⟩⟩
  · intro s
    rw [t.tag,P.idx_inj.extend_apply]
  · intro i s hs
    simpa only [P.idx_inj.extend_apply] using hit i (P.idx s) hs

end Plan

end
end RichBasis.Wide
