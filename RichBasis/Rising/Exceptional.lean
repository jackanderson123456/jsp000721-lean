import RichBasis.Rising.Regular
import RichBasis.Rising.Direct

/-!
# Only the selected triples can enter the forbidden window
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

variable {i : ℕ} {a : P.Task} {p : Tip} {q : P.Cell} {v : ℕ} {b : P.Index}

theorem side_plain {j : ℕ} {F : Finset ℕ}
    (e : P.run i = some (.inr (.inl j),F)) (b : P.Index) :
    P.sideTone i b = normal (P.color b.2.1) := by
  have h : ¬P.special i b := by
    rintro ⟨p,q,F',e',_⟩
    cases Option.some.inj (e.symm.trans e')
  have g : ¬P.chosen i b := by
    rintro ⟨p,q,F',e',_⟩
    cases Option.some.inj (e.symm.trans e')
  rw [sideTone,if_neg h,if_neg g]

theorem opposite (i : ℕ) (p : Tip) (q : P.Cell) (v : ℕ) (h : P.tipTone i p = 0) :
    let b := P.sideTone i (P.indexOf q)
    let d := P.sideTone i (P.indexOf (P.mate p q,v))
    (b = 0 ∧ d = 13) ∨ (b = 13 ∧ d = 0) := by
  have g : ∃ F, P.run i = some (.inr (.inl p.1),F) ∧ p.2 ∈ F := by
    unfold tipTone at h
    split_ifs at h <;> first | assumption | omega
  obtain ⟨F,e,_⟩ := g
  dsimp only
  rw [P.side_plain e,P.side_plain e]
  change (normal (P.color q.1.2.1) = 0 ∧ normal (!P.color q.1.2.1) = 13) ∨
    (normal (P.color q.1.2.1) = 13 ∧ normal (!P.color q.1.2.1) = 0)
  cases P.color q.1.2.1 <;> decide

theorem exceptional {x : ℝ} (e : P.active i = pinKey m)
    (h : P.ordinary q) (r : tipOK m p) (l : P.topAge p q ≤ i)
    (c : Candidate m (P.rad false) x)
    (near : Near (turn m) x (P.merged i p q v) P.tol) :
    P.tipTone i p = 22 ∧ P.sideTone i (P.indexOf q) = 6 ∧
      P.sideTone i (P.indexOf (P.mate p q,v)) = 28 := by
  have eq := P.regular_angle e h r l c near
  apply P.special_only (P.tip_tone i p) (P.side_tone i (P.indexOf q))
    (P.side_tone i (P.indexOf (P.mate p q,v))) (P.opposite i p q v) c
  rw [tone_sub,tone_add]
  rw [merged,P.mate_tone e h r l v,eq] at near
  obtain ⟨d,f⟩ := P.neutral_bounds i (P.indexOf q)
  obtain ⟨g,k⟩ := P.carry_bounds i q.1
  have t := P.tol_le
  have s := P.s_small
  have w := wide_le m
  exact near.move (by linarith) (by linarith)

theorem has_tip (h : P.tipTone i p = 22) :
    ∃ q F, P.run i = some (.inr (.inr (p,q)),F) := by
  unfold tipTone at h
  split_ifs at h <;> first | assumption | omega

theorem has_side (h : P.sideTone i b = 6) : P.special i b := by
  unfold sideTone normal at h
  split_ifs at h <;> first | assumption | omega

theorem has_member (h : P.sideTone i b = 28) : P.chosen i b := by
  unfold sideTone normal at h
  split_ifs at h <;> first | assumption | omega

theorem merged_form (e : P.active i = pinKey m)
    (h : P.ordinary q) (r : tipOK m p) (l : P.topAge p q ≤ i)
    (f : P.ideal i q = P.neutral i (P.indexOf q) + P.carry i q.1)
    (t : P.tipTone i p = 22) (u : P.sideTone i (P.indexOf q) = 6)
    (w : P.sideTone i (P.indexOf (P.mate p q,v)) = 28) :
    P.merged i p q v = P.reset q.1.2.1 + P.carry i q.1 := by
  rw [merged,P.mate_tone e h r l v,t,f,w,neutral,u,if_pos (P.has_side u)]
  have g : P.reset (P.indexOf q).2.1 = P.reset q.1.2.1 := rfl
  rw [g]; unfold tone; push_cast; ring

theorem merged_hit {x : ℝ} (e : P.run i = some a) (key : P.active i = pinKey m)
    (h : P.ordinary q) (r : tipOK m p) (l : P.topAge p q ≤ i)
    (c : Candidate m (P.rad false) x)
    (near : Near (turn m) x (P.merged i p q v) P.tol) :
    a.1 = .inr (.inr (p,q)) ∧ v ∈ a.2 := by
  obtain ⟨t,u,w⟩ := P.exceptional key h r l c near
  obtain ⟨q',F,e'⟩ := P.has_tip t
  obtain ⟨p'',q'',F'',e'',g⟩ := P.has_side u
  have eq := Option.some.inj (e'.symm.trans e'')
  simp only [Prod.mk.injEq,Sum.inr.injEq] at eq
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := eq
  obtain ⟨p'',q'',F'',e'',_,hv⟩ := P.has_member w
  have eq := Option.some.inj (e'.symm.trans e'')
  simp only [Prod.mk.injEq,Sum.inr.injEq] at eq
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := eq
  have ok : P.ordinary q' := (P.run_info e').1.1.2
  have k : q.1.2.2 = q'.1.2.2 := by
    by_contra bad
    have no : ¬ P.highlight i q.1.2.2 := fun z => bad (P.mark_eq e' z).symm
    have same := congrArg (fun z : P.Index => z.2.1) g
    have miss := P.reset_miss q.1 q'.1 h.1.1 ok.1.1 same bad no
    have f := P.regular_angle key h r l c near
    rw [P.merged_form key h r l f t u w,miss] at near
    exact P.diff_clear near c
  rw [Option.some.inj (e.symm.trans e'),P.index_eq q q' g k]
  exact ⟨rfl,hv⟩

theorem merged_zero {F : Finset ℕ}
    (e : P.run i = some (.inr (.inr (p,q)),F)) (hv : v ∈ F) :
    P.merged i p q v = 0 := by
  have key : P.active i = pinKey m := by rw [active,e]; rfl
  have h : P.ordinary q := (P.run_info e).1.1.2
  have r : tipOK m p := (P.run_info e).1.1.1
  have l : P.topAge p q + 2 ≤ i := (P.run_info e).2.1
  have past : q.1.1 ≠ i := by unfold topAge at l; omega
  have t : P.tipTone i p = 22 := by
    have no : ¬∃ G, P.run i = some (.inr (.inl p.1),G) ∧ p.2 ∈ G := by
      rintro ⟨G,a,_⟩
      cases Option.some.inj (e.symm.trans a)
    rw [tipTone,if_neg no,if_pos ⟨q,F,e⟩]
  have u : P.sideTone i (P.indexOf q) = 6 := by
    rw [sideTone,if_pos ⟨p,q,F,e,rfl⟩]
  have w : P.sideTone i (P.indexOf (P.mate p q,v)) = 28 := by
    have no : ¬P.special i (P.indexOf (P.mate p q,v)) := by
      rintro ⟨p',q',F',a,g⟩
      have eq := Option.some.inj (e.symm.trans a)
      simp only [Prod.mk.injEq,Sum.inr.injEq] at eq
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := eq
      have z := congrArg (fun b : P.Index => P.color b.2.1) g
      change (!P.color q.1.2.1) = P.color q.1.2.1 at z
      exact Bool.not_ne_self _ z
    rw [sideTone,if_neg no,if_pos ⟨p,q,F,e,rfl,hv⟩]
  rw [P.merged_form key h r (by omega) (P.on_pin key h past) t u w]
  exact P.reset_hit q.1 (.inr ⟨p,q,F,e,rfl⟩)

end Design

end
end RichBasis.Rising
