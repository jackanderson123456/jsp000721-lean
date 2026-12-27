import RichBasis.Wide.Constants
import RichBasis.Wide.Progression
import RichBasis.Threshold.Boundary

/-!
# Critical counterexamples with any prescribed coefficient

The set may depend on the coefficient. On a full arithmetic progression
a single finite set meets every representation. The lower estimate
counts only h-element subsets, while the upper estimate allows shorter
sums and repetitions.
-/

namespace RichBasis

open Filter

/-- No fixed coefficient at the critical power forces a minimal subbasis. -/
theorem critical_arbitrary (h : ℕ) (hh : 3 ≤ h) (C : ℝ) (hc : 0 < C) :
    ∃ A : Set ℕ, 0 ∉ A ∧ ¬ Basis A (h-1) ∧ Distinct A h ∧
      (∀ᶠ n : ℕ in atTop, C * (n:ℝ)^(h-2) ≤ ((reps A h n).card : ℝ)) ∧
      (∃ a d : ℕ, 0 < a ∧ 0 < d ∧ ∃ F : Finset ℕ, ∀ j : ℕ,
        (∀ T ∈ allReps A h (a+d*j), T.card = h ∧ ∃ x ∈ F, x ∈ T) ∧
        (allReps A h (a+d*j)).card ≤ F.card * (a+d*j)^(h-2)) ∧
      (¬ ∃ B ⊆ A, Minimal Basis B h) ∧
      (¬ ∃ B ⊆ A, Minimal Exact B h) ∧
      (¬ ∃ B ⊆ A, Minimal Distinct B h) := by
  cases h with
  | zero => omega
  | succ m =>
    obtain ⟨w,hd,g⟩ := Wide.arbitrary (m := m) (by omega) hc
    exact ⟨w.A,w.layout.positive,w.least,hd,g,w.progression,w.no_basis,w.no_exact,w.no_distinct⟩

theorem critical_failure {h : ℕ} (hh : 3 ≤ h) {C α : ℝ} (hc : 0 < C)
    (ha : α ≤ ((h-2:ℕ):ℝ)) :
    ∃ A : Set ℕ, Distinct A h ∧
      (∀ᶠ n : ℕ in atTop, C * (n:ℝ)^α ≤ ((reps A h n).card : ℝ)) ∧
      (¬ ∃ B ⊆ A, Minimal Basis B h) ∧
      (¬ ∃ B ⊆ A, Minimal Exact B h) ∧
      (¬ ∃ B ⊆ A, Minimal Distinct B h) := by
  obtain ⟨A,_,_,d,g,_,b,e,f⟩ := critical_arbitrary h hh C hc
  refine ⟨A,d,?_,b,e,f⟩
  apply (g.and (eventually_ge_atTop 1)).mono
  rintro n ⟨r,hn⟩
  have t : (n:ℝ)^α ≤ (n:ℝ)^(h-2) := by
    simpa only [Real.rpow_natCast] using
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n) ha
  exact (mul_le_mul_of_nonneg_left t hc.le).trans r

/-- The coefficient C is fixed on both sides of the decision. -/
theorem fixed_power_iff {h : ℕ} (hh : 3 ≤ h) {C : ℝ} (hc : 0 < C) (α : ℝ) :
    (∀ A : Set ℕ, Basis A h →
      (∀ᶠ n : ℕ in atTop, C*(n:ℝ)^α ≤ ((allReps A h n).card:ℝ)) →
      ∃ B ⊆ A, Minimal Basis B h) ↔ ((h-2:ℕ):ℝ) < α := by
  constructor
  · intro all
    by_contra! ha
    obtain ⟨A,d,g,b,_⟩ := critical_failure hh hc ha
    exact b (all A d.basis (g.mono fun _ e => e.trans (Nat.cast_le.mpr (count_le _ _ _))))
  · intro ha
    exact above_power (by omega) ha C hc

/-- The corresponding exact-length statement, with repetitions allowed. -/
theorem fixed_exact_iff {h : ℕ} (hh : 3 ≤ h) {C : ℝ} (hc : 0 < C) (α : ℝ) :
    (∀ A : Set ℕ, Exact A h →
      (∀ᶠ n : ℕ in atTop, C*(n:ℝ)^α ≤
        (((allReps A h n).filter fun T => T.card = h).card:ℝ)) →
      ∃ B ⊆ A, Minimal Exact B h) ↔ ((h-2:ℕ):ℝ) < α := by
  constructor
  · intro all
    by_contra! ha
    obtain ⟨A,d,g,_,b,_⟩ := critical_failure hh hc ha
    apply b
    apply all A d.exactBasis
    apply g.mono
    intro n e
    apply e.trans
    apply Nat.cast_le.mpr
    refine Finset.card_le_card_of_injOn Finset.val ?_ ?_
    · intro S hs
      obtain ⟨k,hm,he⟩ := mem_reps.mp hs
      exact Finset.mem_filter.mpr
        ⟨mem_allReps.mpr ⟨hm,k.le,(Finset.sum_val S).trans he⟩,k⟩
    · intro S _ T _ e
      exact Finset.val_injective e
  · intro ha A _ g
    exact power_exact (by omega) hc (sub_pos.mpr ha) (by rwa [add_sub_cancel])

end RichBasis
