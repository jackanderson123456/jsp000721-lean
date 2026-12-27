import RichBasis.Strict.State

/-!
# Passing to a single subbasis for three minimality conventions
-/

namespace RichBasis.Strict

open Finset Threshold
noncomputable section
open scoped Classical

open Filter

variable {h D N L : ℕ} {A B : Set ℕ}

structure Protected (B : Set ℕ) (h : ℕ) : Prop where
  positive : 0 ∉ B
  strict : Distinct B h
  unique : ∀ a ∈ B, ∀ m : ℕ, ∃ n > m, ∃ F : Finset ℕ,
    a ∈ F ∧ #F = h ∧ allReps B h n = {F.val}

theorem descend (X : ℕ → State A h L)
    (step : ∀ i : ℕ, (X i).Step (X (i+1)) (Nat.unpair i).1 i) :
    ∃ B ⊆ A, Protected B h := by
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
  have ex : Distinct B h := eventually_atTop.mpr ⟨L,cover⟩
  refine ⟨B,(sub 0).trans (X 0).sub,fun e =>
    (Nat.lt_irrefl 0) ((X 0).pos _ (sub 0 e)),ex,?_⟩
  intro a ha m
  let i := Nat.pair a (m+L)
  have ii : m+L ≤ i := Nat.right_le_pair _ _
  have e : (Nat.unpair i).1 = a := by simp [i]
  have r := (step i).2.2
  rw [e] at r
  obtain ⟨n,g,pin⟩ := r (sub i ha)
  obtain ⟨F,b,k,u⟩ := pin.smaller (sub (i+1))
  obtain ⟨T,t⟩ := cover n (by omega)
  obtain ⟨c,s,y⟩ := mem_reps.mp t
  have hits : T.val ∈ allReps B h n := mem_allReps.mpr ⟨s,c.le,(Finset.sum_val T).trans y⟩
  refine ⟨n,by omega,F,b,k,?_⟩
  ext U
  rw [mem_singleton]
  exact ⟨u U,fun hu => (hu.trans (u _ hits).symm).symm ▸ hits⟩

theorem protect (S : Feasible A h) (hh : 2 ≤ h) :
    ∃ B ⊆ A, Protected B h := by
  obtain ⟨L,⟨X₀⟩⟩ := begin_state S hh
  have can (i : ℕ) (X : State A h L) :
      ∃ Y, X.Step Y (Nat.unpair i).1 i := State.advance S hh X _ i
  choose go step using can
  let X : ℕ → State A h L := Nat.rec X₀ go
  exact descend X (fun i => step i (X i))

end
end RichBasis.Strict
