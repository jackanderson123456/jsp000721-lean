import RichBasis.Wide.Nets
import Mathlib.Data.Nat.Pairing

/-!
# Scheduling all finite tests

The fixed blocks are tested repeatedly. Each group of moving
blocks is tested at all its transversals, but only once each.
This asymmetry will allow an old full block to donate one point.
-/

namespace RichBasis.Wide

open Finset Filter Powers
noncomputable section
variable {m : ℕ}

open Size
open scoped Classical

abbrev Ordinary (m : ℕ) := {u : Key m // High u ∧ u ≠ pinKey m}

theorem ordinary_exists (m : ℕ) : Nonempty (Ordinary m) := by
  let u : Key m := ((0,(pinKey m).1.2),fun _ => 0)
  refine ⟨⟨u,pin_high m,?_⟩⟩
  intro e
  exact (alone_pin m).1 (congrArg (fun k : Key m => k.1.1) e.symm)

structure Plan (m : ℕ) extends Size m where
  nets : toSize.Nets
  t : ℕ
  tw : W ≤ t

namespace Plan
variable (P : Plan m)

/-- The first part of the fixed stock is used at a transversal.
The second consists of two copies of each reserve. -/
abbrev Stock := Fin P.t ⊕ (Bool × Fin P.nets.n × Fin P.t)
abbrev Fixed := Key m × P.Stock
abbrev Group := Option (Fin P.nets.q)
abbrev Mobile := P.Group × Fin P.t

abbrev Cross := Fin P.t → Fin P.K
abbrev CrossP := Fin P.t → Fin P.pinLen
abbrev Check := P.Cross ⊕ (P.Stock × Fin (windowCount m))
abbrev Code := (Ordinary m × P.Check) ⊕ (P.Group × P.CrossP)

def job (a : P.Code) (j : ℕ) : ℕ :=
  Nat.pair j (Fintype.equivFin P.Code a).val + 1

theorem job_lt (a : P.Code) (j : ℕ) : j < P.job a j := by
  unfold job
  exact Nat.lt_succ_of_le (Nat.left_le_pair _ _)

def defaultCode : P.Code :=
  .inl ⟨Classical.choice (ordinary_exists m),.inl (fun _ => ⟨0,P.kpos⟩)⟩

def decode (i : ℕ) : ℕ × P.Code :=
  let j := (i-1).unpair
  if 0 < i then
    if h : j.2 < Fintype.card P.Code then
      (j.1,(Fintype.equivFin P.Code).symm ⟨j.2,h⟩)
    else (0,P.defaultCode)
  else (0,P.defaultCode)

def age (i : ℕ) := (P.decode i).1
def run (i : ℕ) := (P.decode i).2

theorem decode_job (a : P.Code) (j : ℕ) : P.decode (P.job a j) = (j,a) := by
  simp only [decode,job,Nat.add_sub_cancel,Nat.unpair_pair,Nat.zero_lt_succ,if_true]
  rw [dif_pos (Fintype.equivFin P.Code a).isLt]
  simp

@[simp] theorem age_job (a : P.Code) (j : ℕ) : P.age (P.job a j) = j := by
  rw [age,decode_job]

@[simp] theorem run_job (a : P.Code) (j : ℕ) : P.run (P.job a j) = a := by
  rw [run,decode_job]

theorem moving_job {i : ℕ} {g : P.Group} {a : P.CrossP} (e : P.run i = .inr (g,a)) :
    i = P.job (.inr (g,a)) (P.age i) := by
  unfold run age decode at *
  dsimp only at *
  split at e
  · rename_i ip
    rw [if_pos ip]
    split at e
    · rename_i h
      rw [dif_pos h]
      rw [← e,job]
      simp only [Equiv.apply_symm_apply,Fin.val_mk,Nat.pair_unpair]
      omega
    · simp [defaultCode] at e
  · simp [defaultCode] at e

theorem age_lt {i : ℕ} {g : P.Group} {a : P.CrossP} (e : P.run i = .inr (g,a)) :
    P.age i < i := (P.job_lt (.inr (g,a)) (P.age i)).trans_eq (P.moving_job e).symm

theorem finished (j : ℕ) :
    ∀ᶠ i : ℕ in atTop, ∀ g a, P.run i = .inr (g,a) → j ≠ P.age i := by
  apply (eventually_gt_atTop (∑ a : P.Code, P.job a j)).mono
  intro i hi g a e h
  have k : P.job (.inr (g,a)) j ≤ ∑ a : P.Code, P.job a j :=
    single_le_sum (f := fun a => P.job a j) (fun _ _ => Nat.zero_le _) (mem_univ (.inr (g,a) : P.Code))
  have r := P.moving_job e
  rw [← h] at r
  omega

def key : P.Code → Key m
  | .inl (u,_) => u.val
  | .inr _ => pinKey m

def broad : P.Code → Bool
  | .inl (_,.inr _) => true
  | _ => false

theorem key_high (a : P.Code) : High (P.key a) := by
  rcases a with ⟨u,c⟩|t
  · exact u.property.1
  · exact pin_high m

def radius (i : ℕ) := P.rad (P.broad (P.run i))

theorem radius_pos (i : ℕ) : 0 < P.radius i := P.rad_pos _
theorem radius_le (i : ℕ) : P.radius i ≤ 1/100 := P.rad_le _

/-- For a test, use 0 as the target on untested keys. -/
def mainAngle (u : Key m) (a : P.Code) (l : Fin P.t) : ℝ :=
  if u = P.key a then
    match a with
    | .inl (_,.inl f) => -((f l).val * P.step)
    | _ => pole m
  else 0

def fixedAngle (a : P.Code) (u : Key m) (s : P.Stock) : ℝ :=
  let base := match s with
    | .inl l => P.mainAngle u a l
    | .inr (_,k,_) => P.nets.reserve (P.broad a) k
  match a with
  | .inl (v,.inr (s',l)) => if u = v.val ∧ s = s' then -(P.mid l * P.step) else base
  | _ => base

def mobileAngle (i j : ℕ) (g : P.Group) (l : Fin P.t) : ℝ :=
  if j = i then g.elim (pole m) P.nets.shift
  else match P.run i with
    | .inr (g',f) => if j = P.age i ∧ g = g' then -((f l).val * P.step) else pole m
    | _ => pole m

theorem old_angle (j : ℕ) :
    ∀ᶠ i : ℕ in atTop, ∀ g l, P.mobileAngle i j g l = pole m := by
  apply ((P.finished j).and (eventually_gt_atTop j)).mono
  rintro i ⟨fin,lt⟩ g l
  rw [mobileAngle,if_neg lt.ne]
  cases h : P.run i with
  | inl s => rfl
  | inr s =>
    obtain ⟨g',a⟩ := s
    simp [fin g' a h]

end Plan

end
end RichBasis.Wide
