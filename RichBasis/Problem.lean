import RichBasis.Asymptotic

/-!
# The logarithmic problem in the at-most convention

Here the representation count is literally the number of multisets of
at most h terms. We prove both the counting interpretation and the
negation of the proposed implication for each fixed order.
-/

namespace RichBasis

open Filter

/-- All multisets giving the required sum. No bound on multiplicities
beyond the bound on the number of terms. -/
noncomputable def allReps (A : Set ℕ) (h n : ℕ) : Finset (Multiset ℕ) := by
  classical
  exact ((h • (Finset.range (n+1)).val).powerset.toFinset).filter fun T =>
    (∀ x ∈ T, x ∈ A) ∧ T.card ≤ h ∧ T.sum = n

theorem mem_allReps {A : Set ℕ} {h n : ℕ} {T : Multiset ℕ} :
    T ∈ allReps A h n ↔ (∀ x ∈ T, x ∈ A) ∧ T.card ≤ h ∧ T.sum = n := by
  classical
  simp only [allReps, Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_powerset]
  refine ⟨And.right,fun a => ⟨?_,a⟩⟩
  apply Multiset.le_iff_count.mpr
  intro x
  rw [Multiset.count_nsmul]
  by_cases hx : x ∈ T
  · have hxn : x ≤ n := (Multiset.le_sum_of_mem hx).trans a.2.2.le
    have hx' : x ∈ (Finset.range (n+1)).val :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le hxn)
    exact (Multiset.count_le_card x T).trans
      (a.2.1.trans (Nat.le_mul_of_pos_right _ (Multiset.one_le_count_iff_mem.mpr hx')))
  · rw [Multiset.count_eq_zero.mpr hx]
    exact Nat.zero_le _

theorem count_le (A : Set ℕ) (h n : ℕ) :
    (reps A h n).card ≤ (allReps A h n).card := by
  refine Finset.card_le_card_of_injOn Finset.val ?_ ?_
  · intro S hs
    obtain ⟨hc,hm,he⟩ := mem_reps.mp hs
    exact mem_allReps.mpr ⟨hm,hc.le,(Finset.sum_val S).trans he⟩
  · intro S _ T _ e
    exact Finset.val_injective e

/-- The proposed implication in Erdős problem 870 fails at every order
at least three. The same counterexample works for every constant. -/
theorem erdos_870 (h : ℕ) (hh : 3 ≤ h) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ A : Set ℕ, Basis A h →
      (∃ N : ℕ, ∀ n ≥ N, c * Real.log n ≤ ((allReps A h n).card : ℝ)) →
      ∃ B ⊆ A, Minimal Basis B h := by
  rintro ⟨c,hc,H⟩
  obtain ⟨A,ha,hr⟩ := logarithmic h hh
  apply ha.no_minimal
  apply H A ha.distinct.basis
  apply eventually_atTop.mp
  exact (hr c hc).mono fun n hn => hn.trans (Nat.cast_le.mpr (count_le A h n))

/-- A direct version with exactly h distinct summands throughout. -/
theorem distinct_version (h : ℕ) (hh : 3 ≤ h) :
    ∃ A : Set ℕ, 0 ∉ A ∧ Distinct A h ∧
      (∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop,
        c * Real.log n ≤ ((reps A h n).card : ℝ)) ∧
      ¬ ∃ B ⊆ A, Minimal Distinct B h := by
  obtain ⟨A,ha,hr⟩ := logarithmic h hh
  exact ⟨A,ha.positive,ha.distinct,hr,ha.no_minimal_distinct⟩

/-- A direct version with exactly h summands and repetitions permitted.
Even the smaller distinct-term count beats every logarithmic bound. -/
theorem exact_version (h : ℕ) (hh : 3 ≤ h) :
    ∃ A : Set ℕ, 0 ∉ A ∧ Exact A h ∧
      (∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop,
        c * Real.log n ≤ ((reps A h n).card : ℝ)) ∧
      ¬ ∃ B ⊆ A, Minimal Exact B h := by
  obtain ⟨A,ha,hr⟩ := logarithmic h hh
  exact ⟨A,ha.positive,ha.distinct.exactBasis,hr,ha.no_minimal_exact⟩

end RichBasis
