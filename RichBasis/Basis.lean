import RichBasis.Counting
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Finite.Lattice

/-!
# Basis conventions

We separate the weakest representation predicate used in the obstruction
from the strongest one used in construction. The conclusions apply to
every basis convention between them.
-/

namespace RichBasis

open Filter

/-- Unordered sums of at most h terms, with repetition allowed. -/
def Basis (A : Set ℕ) (h : ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ T : Multiset ℕ, (∀ x ∈ T, x ∈ A) ∧ T.card ≤ h ∧ T.sum = n

/-- Unordered sums of exactly h terms, with repetition allowed. -/
def Exact (A : Set ℕ) (h : ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ T : Multiset ℕ, (∀ x ∈ T, x ∈ A) ∧ T.card = h ∧ T.sum = n

/-- Unordered sums of exactly h distinct terms. -/
def Distinct (A : Set ℕ) (h : ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, (reps A h n).Nonempty

theorem Distinct.exactBasis {A : Set ℕ} {h : ℕ} (d : Distinct A h) : Exact A h := by
  apply d.mono
  rintro n ⟨S,hS⟩
  obtain ⟨hc,hm,hs⟩ := mem_reps.mp hS
  exact ⟨S.val, hm, hc, (Finset.sum_val S).trans hs⟩

theorem Exact.basis {A : Set ℕ} {h : ℕ} (e : Exact A h) : Basis A h := by
  apply e.mono
  rintro n ⟨T,hm,hc,hs⟩
  exact ⟨T,hm,hc.le,hs⟩

theorem Distinct.basis {A : Set ℕ} {h : ℕ} (d : Distinct A h) : Basis A h :=
  d.exactBasis.basis

/-- Minimality under deletion of a single element. For the monotone
basis predicates above, this is equivalent to inclusion-minimality. -/
def Minimal (R : Set ℕ → ℕ → Prop) (B : Set ℕ) (h : ℕ) :=
  R B h ∧ ∀ a ∈ B, ¬ R (B \ {a}) h

/-- The subbases are precisely the cofinite subsets in every convention. -/
structure Robust (A : Set ℕ) (h : ℕ) : Prop where
  positive : 0 ∉ A
  order : ¬ Basis A (h-1)
  necessary : ∀ B ⊆ A, Basis B h → (A \ B).Finite
  sufficient : ∀ B : Set ℕ, (A \ B).Finite → Distinct B h

namespace Robust

variable {A B : Set ℕ} {h : ℕ} (u : Robust A h)

theorem distinct (u : Robust A h) : Distinct A h :=
  u.sufficient A (by simp)

theorem iff_cofinite (u : Robust A h) (hB : B ⊆ A) :
    Basis B h ↔ (A \ B).Finite :=
  ⟨u.necessary B hB,fun hf => (u.sufficient B hf).basis⟩

theorem delete (u : Robust A h) (hB : B ⊆ A) (hb : Basis B h) (a : ℕ) :
    Distinct (B \ {a}) h := by
  apply u.sufficient
  refine ((u.necessary B hB hb).union (Set.finite_singleton a)).subset ?_
  rintro x ⟨hx,hx'⟩
  by_cases he : x = a
  · exact .inr he
  · exact .inl ⟨hx,fun ha => hx' ⟨ha, he⟩⟩

theorem no_minimal_with (u : Robust A h) {R : Set ℕ → ℕ → Prop}
    (lower : ∀ S, Distinct S h → R S h) (upper : ∀ S, R S h → Basis S h) :
    ¬ ∃ B ⊆ A, Minimal R B h := by
  rintro ⟨B,hB,hb,hn⟩
  have hb' := upper B hb
  obtain ⟨n,⟨T,hm,_,hs⟩,hp⟩ := (hb'.and (eventually_gt_atTop 0)).exists
  have ht : T ≠ 0 := by intro he; rw [he,Multiset.sum_zero] at hs; omega
  obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero ht
  exact hn a (hm a ha) (lower _ (u.delete hB hb' a))

theorem no_minimal (u : Robust A h) : ¬ ∃ B ⊆ A, Minimal Basis B h :=
  u.no_minimal_with (fun _ d => d.basis) (fun _ e => e)

theorem no_minimal_exact (u : Robust A h) : ¬ ∃ B ⊆ A, Minimal Exact B h :=
  u.no_minimal_with (fun _ d => d.exactBasis) (fun _ e => e.basis)

theorem no_minimal_distinct (u : Robust A h) : ¬ ∃ B ⊆ A, Minimal Distinct B h :=
  u.no_minimal_with (fun _ d => d) (fun _ e => e.basis)

end Robust

end RichBasis
