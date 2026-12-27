import RichBasis.Threshold.State
import Mathlib.Data.Nat.Pairing

/-!
# Passing to the decreasing intersection

Every element is scheduled arbitrarily late. The old cover of n
stabilizes by time n, and the uniqueness imposed at a stage holds
in all later subsets.
-/

namespace RichBasis.Threshold

open Finset ComplexConjugate
noncomputable section

open scoped Classical
open Filter

variable {h D N L : ℕ} {A B : Set ℕ}

/-- The terminal set is a positive exact basis, with arbitrarily large
unique representations of a particular shape for each element. -/
structure Anchored (B : Set ℕ) (h : ℕ) : Prop where
  positive : 0 ∉ B
  exactBasis : Exact B h
  unique : ∀ a ∈ B, ∀ m : ℕ, ∃ z > m, z ∈ B ∧
    allReps B h (a+(h-1)*z) = {special h a z}

theorem descend (hh : 2 ≤ h) (X : ℕ → State A h L)
    (step : ∀ i : ℕ, (X i).Step (X (i+1)) (Nat.unpair i).1 i) :
    ∃ B ⊆ A, Anchored B h := by
  let B := {x | ∀ i : ℕ, x ∈ (X i).set}
  have sub (i : ℕ) : B ⊆ (X i).set := fun _ e => e i
  have dec : Antitone (fun i => (X i).set) := antitone_nat_of_succ_le (fun i => (step i).1)
  have stable (n x) (hx : x ∈ (X n).set) (xn : x ≤ n) : x ∈ B := by
    intro i
    rcases le_total i n with le|ge
    · exact dec le hx
    induction i,ge using Nat.le_induction with
    | base => exact hx
    | succ i hi ih => exact (step i).2.1 x ih (xn.trans hi)
  have cover (n) (hn : L ≤ n) : Covers B h n := ((X n).cover n hn).move (stable n)
  have ex : Exact B h := eventually_atTop.mpr ⟨L,cover⟩
  refine ⟨B,(sub 0).trans (X 0).sub,fun e =>
    (Nat.lt_irrefl 0) ((X 0).pos _ (sub 0 e)),ex,?_⟩
  intro a ha m
  let i := Nat.pair a (m+L)
  have ii : m+L ≤ i := Nat.right_le_pair _ _
  have e : (Nat.unpair i).1 = a := by simp [i]
  have r := (step i).2.2
  rw [e] at r
  obtain ⟨z,hz,pin⟩ := r (sub i ha)
  have zl : z ≤ a+(h-1)*z :=
    (Nat.le_mul_of_pos_left _ (by omega : 0 < h-1)).trans (Nat.le_add_left _ _)
  obtain ⟨T,mem,len,sum⟩ := cover (a+(h-1)*z) (by omega)
  have hits : T ∈ allReps B h (a+(h-1)*z) := mem_allReps.mpr ⟨mem,len.le,sum⟩
  have uniq := pin.smaller (sub (i+1))
  have he : T = special h a z := uniq T hits
  refine ⟨z,by omega,mem z ?_,?_⟩
  · rw [he,special]
    exact Multiset.mem_cons.mpr (.inr (Multiset.mem_replicate.mpr ⟨by omega,rfl⟩))
  · ext U
    rw [mem_singleton]
    exact ⟨uniq U,fun hu => (hu.trans he.symm).symm ▸ hits⟩

theorem Supply.anchored (S : Supply A h D N) (hd : 1 ≤ D) (hh : 2 ≤ h) :
    ∃ B ⊆ A, Anchored B h := by
  obtain ⟨X₀⟩ := begin_state S hh
  let L := N+(h+1)^D
  have can (i : ℕ) (X : State A h L) :
      ∃ Y, X.Step Y (Nat.unpair i).1 i := State.advance S hd hh X _ i
  choose go step using can
  let X : ℕ → State A h L := Nat.rec X₀ go
  exact descend hh X (fun i => step i (X i))

end
end RichBasis.Threshold
