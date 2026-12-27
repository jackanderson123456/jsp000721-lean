import RichBasis.Rising.Schedule
import RichBasis.Rising.Angles

/-!
# Prescribing a phase for every independent position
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

/-- An index identifies the base of a block or a singleton. -/
abbrev Index := ℕ × P.Stem × ℕ

def indexOf (q : P.Cell) : P.Index := (q.1.1,q.1.2.1,q.2)

def flag (i : ℕ) (b : P.Index) : Prop :=
  ∃ d F, P.run i = some (.inl d,F) ∧ b = P.indexOf (d,b.2.2) ∧ b.2.2 ∈ F

def special (i : ℕ) (b : P.Index) : Prop :=
  ∃ p q F, P.run i = some (.inr (.inr (p,q)),F) ∧ b = P.indexOf q

def chosen (i : ℕ) (b : P.Index) : Prop :=
  ∃ p q F, P.run i = some (.inr (.inr (p,q)),F) ∧
    b = P.indexOf (P.mate p q,b.2.2) ∧ b.2.2 ∈ F

def highlight (i : ℕ) (k : ℕ) : Prop :=
  (∃ d F, P.run i = some (.inl d,F) ∧ d.2.2 = k) ∨
  (∃ p q F, P.run i = some (.inr (.inr (p,q)),F) ∧ q.1.2.2 = k)

def shine (i k : ℕ) : ℝ := if P.highlight i k then P.step else 0

def carry (i : ℕ) (d : P.Line) : ℝ := d.2.1.elim (fun _ => P.shine i d.2.2) (fun _ => 0)

def reset (e : P.Stem) : ℝ := e.elim (fun _ => -P.step) (fun _ => 0)

def tipTone (i : ℕ) (p : Tip) : ℤ :=
  if ∃ F, P.run i = some (.inr (.inl p.1),F) ∧ p.2 ∈ F then 0
  else if ∃ q F, P.run i = some (.inr (.inr (p,q)),F) then 22 else 19

def sideTone (i : ℕ) (b : P.Index) : ℤ :=
  if P.special i b then 6 else if P.chosen i b then 28 else normal (P.color b.2.1)

def neutral (i : ℕ) (b : P.Index) : ℝ :=
  tone m (P.sideTone i b) + if P.special i b then P.reset b.2.1 else 0

/-- Reserves with index none have angle zero on keys with no restrictions. -/
def table : P.Shelf → ℝ
  | none => 0
  | some (a,k) => P.nets.reserve false a + k.val*P.step

def replaceZero (i : ℕ) (u : Key m) (l : P.Shelf) : ℝ :=
  if P.run i ≠ none ∧ u = P.active i ∧ l = none then pole m else P.table l

def itemAngle (i : ℕ) (u : Key m) (b : Bool) (l : P.Shelf) : ℝ :=
  let x := P.replaceZero i u l
  if u = pinKey m ∨ u = P.active i ∨ b = P.goodType x then x else tone m (normal b)

def here (i : ℕ) : P.Stem → ℝ
  | .inl (.inr (some g)) => P.nets.shift g
  | .inr ((u,b),some l) => P.itemAngle i u b l
  | e => if P.owner e = pinKey m ∨ P.owner e = P.active i then pole m
           else tone m (normal (P.color e))

def baseAngle (i : ℕ) (b : P.Index) : ℝ :=
  if b.1 = i then P.here i b.2.1
  else if P.owner b.2.1 = pinKey m ∨ P.owner b.2.1 = P.active i then
    if P.flag i b then P.reset b.2.1 else pole m
  else P.neutral i b

def ideal (i : ℕ) (q : P.Cell) : ℝ := P.baseAngle i (P.indexOf q) + P.carry i q.1

def merged (i : ℕ) (p : Tip) (q : P.Cell) (v : ℕ) : ℝ :=
  tone m (P.tipTone i p) + P.ideal i q - P.ideal i (P.mate p q,v)

theorem index_eq (q q' : P.Cell) (e : P.indexOf q = P.indexOf q')
    (k : q.1.2.2 = q'.1.2.2) : q = q' := by
  unfold indexOf at e
  exact Prod.ext (Prod.ext (Prod.mk.inj e).1 (Prod.ext (Prod.mk.inj (Prod.mk.inj e).2).1 k))
    (Prod.mk.inj (Prod.mk.inj e).2).2

theorem carry_bounds (i : ℕ) (d : P.Line) : 0 ≤ P.carry i d ∧ P.carry i d ≤ P.step := by
  rcases d with ⟨j,e|z,k⟩
  · change 0 ≤ P.shine i k ∧ P.shine i k ≤ P.step
    unfold shine; split <;> constructor <;> linarith [P.spos]
  · exact ⟨le_rfl,P.spos.le⟩

theorem shine_small (i k : ℕ) : 0 ≤ P.shine i k ∧ P.shine i k ≤ 1/10000 := by
  have h := P.s_small.trans (show wide m / 100 ≤ 1/10000 by linarith [wide_le m])
  unfold shine; split <;> constructor <;> linarith [P.spos]

theorem tip_tone (i : ℕ) (p : Tip) : TipTone (P.tipTone i p) := by
  unfold tipTone TipTone
  split_ifs <;> omega

theorem side_tone (i : ℕ) (b : P.Index) : SideTone (P.sideTone i b) := by
  unfold sideTone
  split_ifs
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inr rfl))
  · exact normal_side _

theorem neutral_bounds (i : ℕ) (b : P.Index) :
    tone m (P.sideTone i b) - P.step ≤ P.neutral i b ∧
      P.neutral i b ≤ tone m (P.sideTone i b) := by
  have z : -P.step ≤ P.reset b.2.1 ∧ P.reset b.2.1 ≤ 0 := by
    unfold reset
    cases b.2.1 <;> simp [P.spos.le]
  unfold neutral
  split <;> constructor <;> linarith [P.spos]

theorem late_side {i : ℕ} {b : P.Index} (h : i ≤ b.1+1) :
    ¬ P.special i b ∧ ¬ P.chosen i b := by
  constructor
  · rintro ⟨p,q,F,e,rfl⟩
    have l : max p.1 q.1.1 + 2 ≤ i := (P.run_info e).2.1
    change i ≤ q.1.1 + 1 at h
    omega
  · rintro ⟨p,q,F,e,a,_⟩
    have v : b.1 = max p.1 q.1.1-1 := congrArg Prod.fst a
    have l : max p.1 q.1.1 + 2 ≤ i := (P.run_info e).2.1
    omega

theorem old_tip (p : Tip) :
    ∀ᶠ i : ℕ in atTop, 9*peak m ≤ tone m (P.tipTone i p) ∧
      tone m (P.tipTone i p) ≤ 11*peak m := by
  apply (P.late (p.1+1)).mono
  intro i h
  have no : ¬ ∃ F, P.run i = some (.inr (.inl p.1),F) ∧ p.2 ∈ F := by
    rintro ⟨F,e,_⟩
    exact Nat.not_succ_le_self _ (h _ e)
  have h1 := peak_large P.hm
  have h2 := real_m P.hm
  rw [tipTone,if_neg no]
  split <;> unfold tone <;> norm_num <;> constructor <;> linarith

end Design

end
end RichBasis.Rising
