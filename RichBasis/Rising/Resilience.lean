import RichBasis.Rising.Matching
import RichBasis.Rising.Resistance

/-!
# Robust lower estimates and matching obstruction sizes
-/

namespace RichBasis.Rising

open Finset Filter Powers
open Wide hiding World Layout Plan Block
open Wide.Size
open scoped Classical
noncomputable section
variable {m : ℕ}

open Real

def multiplier (n : ℕ) := log (log n) / log (log (log n))

namespace Site
variable (w : Site m)

theorem resilience (h : w.controlled) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      (∀ U : Finset ℕ, ((#U:ℕ):ℝ) ≤ c*multiplier n →
        c*(n:ℝ)^(m-1)*multiplier n ≤ ((reps (w.world.A \ ↑U) (m+1) n).card:ℝ)) ∧
      (∃ E ⊆ reps w.world.A (m+1) n, (↑E : Set (Finset ℕ)).PairwiseDisjoint id ∧
        2*c*multiplier n ≤ ((#E:ℕ):ℝ) * (↑(m+1:ℕ):ℝ)) := by
  obtain ⟨d,p,l⟩ := w.quantitative h
  refine ⟨d/2,by positivity,?_⟩
  apply (l.and (eventually_gt_atTop 0)).mono
  rintro n ⟨a,hn⟩
  change d*(n:ℝ)^(m-1)*multiplier n ≤ _ at a
  have pos : 0 ∉ w.world.A := w.world.layout.positive
  constructor
  · intro U g
    have b : ((reps w.world.A (m+1) n).card:ℝ) ≤
        ((reps (w.world.A \ ↑U) (m+1) n).card:ℝ) + ((#U:ℕ):ℝ)*(n:ℝ)^(m-1) :=
      by exact_mod_cast deletion_loss w.P.hm pos hn U
    linarith [mul_le_mul_of_nonneg_right g (by positivity : 0 ≤ (n:ℝ)^(m-1))]
  · obtain ⟨E,g,f,k⟩ := matching_lower w.P.hm pos hn
    refine ⟨E,g,f,?_⟩
    have b : ((reps w.world.A (m+1) n).card:ℝ) ≤
        ((#E:ℕ):ℝ) * (↑(m+1:ℕ):ℝ) * (n:ℝ)^(m-1) := by exact_mod_cast k
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (n:ℝ)^(m-1))
    linarith

end Site

end
end RichBasis.Rising
