import RichBasis.Threshold.Theorem
import RichBasis.Threshold.Example

/-!
# A non-vacuous answer to the sufficient-function question

Erdős and Nathanson (1987), page 93, third question. The example
exceeds the threshold already with distinct summands. The implication
works with the larger count, including repetitions and short sums.
-/

namespace RichBasis
open Filter

theorem sufficient_function (h : ℕ) (hh : 3 ≤ h) :
    ∃ u : ℕ → ℝ, Tendsto u atTop atTop ∧
      (∃ A : Set ℕ, 0 ∉ A ∧ ¬ Basis A (h-1) ∧ Distinct A h ∧
        ∀ᶠ n : ℕ in atTop, u n < ((reps A h n).card:ℝ)) ∧
      ∀ A : Set ℕ, (∀ᶠ n : ℕ in atTop, u n < ((allReps A h n).card:ℝ)) →
        ∃ B ⊆ A, 0 ∉ B ∧ ¬ Basis B (h-1) ∧
          Minimal Basis B h ∧ Minimal Exact B h := by
  let r := ((h-2:ℕ):ℝ) + 1/2
  have rp : 0 < r := by unfold r; positivity
  refine ⟨fun n => (n:ℝ)^r,(tendsto_rpow_atTop rp).comp tendsto_natCast_atTop_atTop,?_,?_⟩
  · obtain ⟨A,pa,la,da,rich⟩ := Threshold.attainable (h := h) (by omega)
    refine ⟨A,pa,la,da,?_⟩
    apply ((rich (1/2) (by norm_num) 2 (by norm_num)).and (eventually_gt_atTop 0)).mono
    rintro n ⟨b,large⟩
    have p := Real.rpow_pos_of_pos (show (0:ℝ) < n by exact_mod_cast large) r
    change 2 * (n:ℝ)^r ≤ _ at b
    linarith
  · intro A growth
    exact power_sufficient (h := h) (by omega) (c := 1) (ε := 1/2)
      (by norm_num) (by norm_num) (growth.mono fun _ hn => by rw [one_mul]; exact hn.le)

end RichBasis
