import RichBasis.Strict.Limit
import RichBasis.Strict.Slow
import RichBasis.Threshold.Power
import RichBasis.Rising.Theorem

/-!
# The same subbasis is minimal in all three senses
-/

namespace RichBasis
open Filter Asymptotics

namespace Strict.Protected

variable {h : ℕ} {A B : Set ℕ}

theorem required (E : Strict.Protected B h) (sub : A ⊆ B)
    {r : ℕ} (le : r ≤ h) (basis : Basis A r) (a : ℕ) (ha : a ∈ B) :
    a ∈ A ∧ r = h := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp basis
  obtain ⟨y,large,F,b,k,u⟩ := E.unique a ha n
  obtain ⟨T,m,c,s⟩ := hn y large.le
  have e : T ∈ allReps B h y :=
    mem_allReps.mpr ⟨fun _ hx => sub (m _ hx),c.trans le,s⟩
  rw [u,Finset.mem_singleton] at e
  rw [e] at m c
  rw [← Finset.card_def,k] at c
  exact ⟨m _ b,by omega⟩

theorem minimal (E : Strict.Protected B h) : Minimal Basis B h := by
  refine ⟨E.strict.basis,fun a ha r => ?_⟩
  exact (E.required Set.sdiff_subset le_rfl r a ha).1.2 rfl

theorem minimal_exact (E : Strict.Protected B h) : Minimal Exact B h :=
  ⟨E.strict.exactBasis,fun a ha r => E.minimal.2 a ha r.basis⟩

theorem minimal_distinct (E : Strict.Protected B h) : Minimal Distinct B h :=
  ⟨E.strict,fun a ha r => E.minimal.2 a ha r.basis⟩

theorem least (E : Strict.Protected B h) (hh : 2 ≤ h) : ¬ Basis B (h-1) := by
  intro basis
  obtain ⟨n,⟨T,m,_,s⟩,p⟩ := (E.strict.exactBasis.and (eventually_gt_atTop 0)).exists
  obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero (s := T)
    (by intro e; rw [e,Multiset.sum_zero] at s; omega)
  have := (E.required Set.Subset.rfl (by omega) basis a (m a ha)).2
  omega

end Strict.Protected

/-- Theorem 13. A surplus in the most permissive representation count
forces one subbasis minimal for all three conventions. -/
theorem power_simultaneous {h : ℕ} {A : Set ℕ} (hh : 2 ≤ h) {c α : ℝ}
    (hc : 0 < c) (ha : ((h-2:ℕ):ℝ) < α)
    (g : ∀ᶠ n : ℕ in atTop, c*(n:ℝ)^α ≤ ((allReps A h n).card:ℝ)) :
    ∃ B ⊆ A, 0 ∉ B ∧ ¬ Basis B (h-1) ∧ Minimal Basis B h ∧
      Minimal Exact B h ∧ Minimal Distinct B h ∧
      ∀ a ∈ B, ∀ L : ℕ, ∃ n > L, ∃ F : Finset ℕ,
        a ∈ F ∧ F.card = h ∧ allReps B h n = {F.val} := by
  obtain ⟨D,hd,N,S⟩ := Threshold.power_supply (A := A) (h := h) (sub_pos.mpr ha) hc
    (by rwa [add_sub_cancel])
  obtain ⟨B,sub,e⟩ := Strict.protect (Strict.fixed S hd hh) hh
  exact ⟨B,sub,e.positive,e.least hh,e.minimal,e.minimal_exact,e.minimal_distinct,e.unique⟩

/-- There is no gap in the exponent even when the output must satisfy
all three minimality requirements simultaneously. -/
theorem simultaneous_iff {h : ℕ} (hh : 3 ≤ h) {c : ℝ} (hc : 0 < c) (α : ℝ) :
    (∀ A : Set ℕ, Basis A h →
      (∀ᶠ n : ℕ in atTop, c*(n:ℝ)^α ≤ ((allReps A h n).card:ℝ)) →
      ∃ B ⊆ A, Minimal Basis B h ∧ Minimal Exact B h ∧ Minimal Distinct B h) ↔
        ((h-2:ℕ):ℝ) < α := by
  constructor
  · intro H
    by_contra! le
    obtain ⟨A,_,_,d,b,_,_,e,_⟩ := critical_divergence h hh
    have u : ∀ᶠ n : ℕ in atTop, c*(n:ℝ)^α ≤ ((allReps A h n).card:ℝ) := by
      apply ((b c).and (eventually_ge_atTop 1)).mono
      rintro n ⟨r,hn⟩
      have l : (n:ℝ)^α ≤ (n:ℝ)^(h-2) := by
        simpa only [Real.rpow_natCast] using
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n) le
      exact (mul_le_mul_of_nonneg_left l hc.le).trans
        (r.trans (Nat.cast_le.mpr (count_le _ _ _)))
    obtain ⟨B,sub,m,_⟩ := H A d.basis u
    exact e ⟨B,sub,m⟩
  · intro le A _ g
    obtain ⟨B,s,_,_,b,e,d,_⟩ := power_simultaneous (A := A) (by omega) hc le g
    exact ⟨B,s,b,e,d⟩

/-- The same answer for the distinct convention alone, using only
unordered sets of h distinct elements in the hypothesis. -/
theorem fixed_distinct_iff {h : ℕ} (hh : 3 ≤ h) {c : ℝ} (hc : 0 < c) (α : ℝ) :
    (∀ A : Set ℕ, Distinct A h →
      (∀ᶠ n : ℕ in atTop, c*(n:ℝ)^α ≤ ((reps A h n).card:ℝ)) →
      ∃ B ⊆ A, Minimal Distinct B h) ↔ ((h-2:ℕ):ℝ) < α := by
  constructor
  · intro H
    by_contra! le
    obtain ⟨A,_,_,d,b,_,_,_,_,e⟩ := critical_divergence h hh
    apply e (H A d ?_)
    apply ((b c).and (eventually_ge_atTop 1)).mono
    rintro n ⟨r,hn⟩
    have l : (n:ℝ)^α ≤ (n:ℝ)^(h-2) := by
      simpa only [Real.rpow_natCast] using
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n) le
    exact (mul_le_mul_of_nonneg_left l hc.le).trans r
  · intro ha A d g
    obtain ⟨B,sub,_,_,e⟩ := (simultaneous_iff hh hc α).mpr ha A d.basis
      (g.mono fun _ t => t.trans (Nat.cast_le.mpr (count_le _ _ _)))
    exact ⟨B,sub,e⟩

/-- Theorem 14. A subpower multiplier at the critical exponent suffices.
The input counts even short sums and repetitions. Every element of the
resulting common minimal subbasis is indispensable at arbitrarily large
targets witnessed by unique sets of h distinct elements. -/
theorem slow_simultaneous (h : ℕ) (hh : 2 ≤ h) :
    ∃ K : ℝ, 0 < K ∧
      (∀ ε : ℝ, 0 < ε → Strict.drift h K =o[atTop] (fun n : ℕ => (n:ℝ)^ε)) ∧
      ∀ c : ℝ, 0 < c → ∀ A : Set ℕ,
        (∀ᶠ n : ℕ in atTop,
          c*(n:ℝ)^(h-2) * Real.exp (K * (Real.log n)^(1-1/((h:ℝ)*(h+2)))) ≤
            ((allReps A h n).card:ℝ)) →
        ∃ B ⊆ A, 0 ∉ B ∧ ¬ Basis B (h-1) ∧ Minimal Basis B h ∧
          Minimal Exact B h ∧ Minimal Distinct B h ∧
          ∀ a ∈ B, ∀ L : ℕ, ∃ n > L, ∃ F : Finset ℕ,
            a ∈ F ∧ F.card = h ∧ allReps B h n = {F.val} := by
  obtain ⟨W,p,g⟩ := Strict.subpower_feasible hh
  refine ⟨7*W+1,by positivity,fun _ he => Strict.small_drift _ _ he,?_⟩
  intro c hc A a
  rw [← Strict.exponent_eq hh] at a
  have key := g A (((Strict.transfer hh (7*W) hc).and a).mono
    (fun n x => x.1.trans x.2))
  obtain ⟨B,s,e⟩ := Strict.protect key hh
  exact ⟨B,s,e.positive,e.least hh,e.minimal,e.minimal_exact,e.minimal_distinct,e.unique⟩

end RichBasis
