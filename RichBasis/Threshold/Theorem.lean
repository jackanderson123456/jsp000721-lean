import RichBasis.Threshold.Minimal
import RichBasis.Threshold.Power

/-!
# A sufficient growth condition for a minimal subbasis

The input is the total count of multisets of at most h nonnegative
summands, repetitions allowed. The output is a common minimal subbasis
for both conventions, of least order h. It even has prescribed unique
representations witnessing the indispensability of every element.
-/

namespace RichBasis

open Filter Threshold

variable {h : ℕ} {A : Set ℕ} {c ε : ℝ}

/-- A stronger witness form of the sufficient condition. -/
theorem power_anchors (hh : 2 ≤ h) (hc : 0 < c) (he : 0 < ε)
    (growth : ∀ᶠ n : ℕ in atTop,
      c*(n:ℝ)^(((h-2:ℕ):ℝ)+ε) ≤ ((allReps A h n).card:ℝ)) :
    ∃ B ⊆ A, 0 ∉ B ∧ Exact B h ∧
      ∀ a ∈ B, ∀ m : ℕ, ∃ z > m, z ∈ B ∧
        allReps B h (a+(h-1)*z) = {a ::ₘ Multiset.replicate (h-1) z} := by
  obtain ⟨D,hd,N,S⟩ := power_supply he hc growth
  obtain ⟨B,sub,r⟩ := S.anchored hd hh
  exact ⟨B,sub,r.positive,r.exactBasis,r.unique⟩

/-- Total counts above the critical exponent force a minimal subbasis.
No independence assumption on the representations is made. -/
theorem power_sufficient (hh : 2 ≤ h) (hc : 0 < c) (he : 0 < ε)
    (growth : ∀ᶠ n : ℕ in atTop,
      c*(n:ℝ)^(((h-2:ℕ):ℝ)+ε) ≤ ((allReps A h n).card:ℝ)) :
    ∃ B ⊆ A, 0 ∉ B ∧ ¬ Basis B (h-1) ∧
      Minimal Basis B h ∧ Minimal Exact B h := by
  obtain ⟨D,hd,N,S⟩ := power_supply he hc growth
  obtain ⟨B,sub,r⟩ := S.anchored hd hh
  exact ⟨B,sub,r.positive,r.least hh,r.minimal hh,r.minimal_exact hh⟩

/-- In the original exact-length convention just count size-h
multisets (the potential input set may contain zero). -/
theorem power_exact (hh : 2 ≤ h) (hc : 0 < c) (he : 0 < ε)
    (growth : ∀ᶠ n : ℕ in atTop,
      c*(n:ℝ)^(((h-2:ℕ):ℝ)+ε) ≤
        (((allReps A h n).filter fun T => T.card = h).card:ℝ)) :
    ∃ B ⊆ A, Minimal Exact B h := by
  obtain ⟨B,sub,_,_,_,min⟩ := power_sufficient (A := A) hh hc he
    (growth.mono fun _ g => g.trans (Nat.cast_le.mpr (Finset.card_filter_le _ _)))
  exact ⟨B,sub,min⟩

end RichBasis
