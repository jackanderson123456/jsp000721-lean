import RichBasis.Rising.Catalog

/-!
# A finite schedule at each age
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

def jobs (j : ℕ) := (P.resources j).filter (fun a => P.allowed a ∧ P.latest a.1 = j)

theorem jobs_iff {j : ℕ} {a : P.Task} :
    a ∈ P.jobs j ↔ P.allowed a ∧ P.latest a.1 = j := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  rw [← h.2]
  exact P.resources_ok h.1

def count (j : ℕ) := Fintype.card (↥(P.jobs j))

def lookup (j : ℕ) := (Fintype.equivFin (↥(P.jobs j))).symm

def run (i : ℕ) : Option P.Task :=
  let b := Nat.unpair (i-2)
  if 2 ≤ i then
    if h : b.2 < P.count b.1 then some (P.lookup b.1 ⟨b.2,h⟩).val else none
  else none

theorem run_info {i : ℕ} {a : P.Task} (e : P.run i = some a) :
    P.allowed a ∧ P.latest a.1 + 2 ≤ i ∧
      ∃ v < P.count (P.latest a.1), i = Nat.pair (P.latest a.1) v + 2 := by
  unfold run at e
  dsimp only at e
  split at e
  · rename_i g
    split at e
    · rename_i h
      let b := Nat.unpair (i-2)
      let z := P.lookup b.1 ⟨b.2,h⟩
      have f : z.val = a := Option.some.inj e
      have mem : a ∈ P.jobs b.1 := f ▸ z.property
      obtain ⟨ok,l⟩ := P.jobs_iff.mp mem
      have q : i = Nat.pair b.1 b.2 + 2 := by
        unfold b
        rw [Nat.pair_unpair]
        omega
      rw [l]
      exact ⟨ok,by have := Nat.left_le_pair b.1 b.2; omega,_,h,q⟩
    · contradiction
  · contradiction

theorem scheduled {a : P.Task} (h : P.allowed a) :
    ∃ i, P.run i = some a := by
  let j := P.latest a.1
  let x : ↥(P.jobs j) := ⟨a,P.jobs_iff.mpr ⟨h,rfl⟩⟩
  let y := (Fintype.equivFin (↥(P.jobs j))) x
  refine ⟨Nat.pair j y.val + 2,?_⟩
  unfold run
  rw [Nat.add_sub_cancel,Nat.unpair_pair]
  dsimp only
  rw [if_pos (Nat.le_add_left _ _)]
  rw [dif_pos (show y.val < P.count j from y.isLt)]
  have f : P.lookup j y = x := (Fintype.equivFin (↥(P.jobs j))).symm_apply_apply x
  exact congrArg (fun z : ↥(P.jobs j) => some z.val) f

theorem late (L : ℕ) : ∀ᶠ i : ℕ in atTop, ∀ a : P.Task, P.run i = some a → L ≤ P.source a.1 := by
  let bound := fun j => ∑ k ∈ range (P.count j), (Nat.pair j k + 2)
  apply (eventually_gt_atTop (∑ j ∈ range (L+1), bound j)).mono
  intro i hi a e
  obtain ⟨_,_,k,hk,rfl⟩ := P.run_info e
  by_contra! h
  have t : P.latest a.1 ∈ range (L+1) := mem_range.mpr (by have := P.source_le a.1; omega)
  have l : Nat.pair (P.latest a.1) k + 2 ≤ bound (P.latest a.1) :=
    single_le_sum (f := fun k => Nat.pair (P.latest a.1) k + 2)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr hk)
  exact (not_lt_of_ge (l.trans (single_le_sum (f := bound) (fun _ _ => Nat.zero_le _) t))) hi

def active (i : ℕ) : Key m :=
  match P.run i with
  | none => pinKey m
  | some a => P.who a.1

theorem active_high (i : ℕ) : High (P.active i) := by
  unfold active
  split
  · exact pin_high _
  · rename_i a h
    exact P.who_high (P.run_info h).1


end Design

end
end RichBasis.Rising
