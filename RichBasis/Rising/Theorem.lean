import RichBasis.Rising.Resilience
import RichBasis.Rising.Force

/-!
# One basis exceeding every constant at the critical exponent

The same set works for every real coefficient. Its representations
counted here are unordered sets of exactly h distinct positive integers.
All three assertions of nonminimality concern subbases of the same order.
-/

namespace RichBasis
open Filter

/-- Theorem 11. Even divergence of the critical ratio does not suffice. -/
theorem critical_divergence (h : ℕ) (hh : 3 ≤ h) :
    ∃ A : Set ℕ, 0 ∉ A ∧ ¬ Basis A (h-1) ∧ Distinct A h ∧
      (∀ C : ℝ, ∀ᶠ n : ℕ in atTop, C * (n:ℝ)^(h-2) ≤ ((reps A h n).card : ℝ)) ∧
      Tendsto (fun n : ℕ => ((reps A h n).card : ℝ) / (n:ℝ)^(h-2)) atTop atTop ∧
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
        c * (n:ℝ)^(h-2) * (Real.log (Real.log n) / Real.log (Real.log (Real.log n))) ≤
          ((reps A h n).card : ℝ)) ∧
      (¬ ∃ B ⊆ A, Minimal Basis B h) ∧
      (¬ ∃ B ⊆ A, Minimal Exact B h) ∧
      (¬ ∃ B ⊆ A, Minimal Distinct B h) := by
  cases h with
  | zero => omega
  | succ m =>
    obtain ⟨w,g⟩ := Rising.Site.controlled_site (m := m) (by omega)
    let W := w.world
    have r := W.unbounded_ratio w.stocked
    refine ⟨W.A,W.layout.positive,W.least,W.distinct w.stocked,r,?_,w.quantitative g,
      W.no_basis w.rules,W.no_exact w.rules,W.no_distinct w.rules⟩
    apply tendsto_atTop.2
    intro C
    apply ((r C).and (eventually_gt_atTop 0)).mono
    rintro n ⟨h,hn⟩
    exact (le_div_iff₀ (by positivity : (0:ℝ) < (n:ℝ)^(m-1))).2 h


open Finset Rising

/-- The same rate also measures worst-case tolerance to deletions.
The deleted set U may vary with the target. On an unbounded sequence
even the more permissive convention has a transversal of matching size. -/
theorem critical_resilience (h : ℕ) (hh : 3 ≤ h) :
    ∃ A : Set ℕ, 0 ∉ A ∧ ¬ Basis A (h-1) ∧ Distinct A h ∧
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
        (∀ U : Finset ℕ, ((#U:ℕ):ℝ) ≤ c*multiplier n →
          c*(n:ℝ)^(h-2)*multiplier n ≤ ((reps (A \ ↑U) h n).card:ℝ)) ∧
        (∃ E ⊆ reps A h n, (↑E : Set (Finset ℕ)).PairwiseDisjoint id ∧
          2*c*multiplier n ≤ ((#E:ℕ):ℝ) * h)) ∧
      (∀ N : ℕ, ∃ n ≥ N, ∃ U : Finset ℕ,
        ((#U:ℕ):ℝ) ≤ 4*multiplier n ∧
        (∀ T ∈ allReps A h n, T.card = h ∧ ∃ x ∈ U, x ∈ T) ∧
        (allReps A h n).card ≤ #U*n^(h-2)) ∧
      (¬ ∃ B ⊆ A, Minimal Basis B h) ∧
      (¬ ∃ B ⊆ A, Minimal Exact B h) ∧
      (¬ ∃ B ⊆ A, Minimal Distinct B h) := by
  cases h with
  | zero => omega
  | succ m =>
    obtain ⟨w,g⟩ := Site.controlled_site (m := m) (by omega)
    let W := w.world
    exact ⟨W.A,W.layout.positive,W.least,W.distinct w.stocked,
      w.resilience g,w.matching,W.no_basis w.rules,W.no_exact w.rules,W.no_distinct w.rules⟩

end RichBasis
