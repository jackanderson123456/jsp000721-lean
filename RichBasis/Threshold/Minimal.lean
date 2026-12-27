import RichBasis.Threshold.Limit

/-!
# Minimality and least order
-/

namespace RichBasis.Threshold

open Finset ComplexConjugate
noncomputable section

open Filter

variable {h : ℕ} {A B : Set ℕ}

namespace Anchored

theorem required (E : Anchored B h) (hh : 2 ≤ h) (sub : A ⊆ B)
    {r : ℕ} (le : r ≤ h) (basis : Basis A r) (a : ℕ) (ha : a ∈ B) :
    a ∈ A ∧ r = h := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp basis
  obtain ⟨z,large,_,u⟩ := E.unique a ha n
  have b : z ≤ a+(h-1)*z :=
    (Nat.le_mul_of_pos_left _ (by omega : 0 < h-1)).trans (Nat.le_add_left _ _)
  obtain ⟨T,m,c,s⟩ := hn _ (large.le.trans b)
  have e : T ∈ allReps B h (a+(h-1)*z) :=
    mem_allReps.mpr ⟨fun _ hx => sub (m _ hx),c.trans le,s⟩
  rw [u,mem_singleton] at e
  rw [e] at m c
  rw [special_len (by omega)] at c
  exact ⟨m _ mem_special,by omega⟩

theorem minimal (E : Anchored B h) (hh : 2 ≤ h) : Minimal Basis B h := by
  refine ⟨E.exactBasis.basis,fun a ha r => ?_⟩
  exact (E.required hh Set.sdiff_subset le_rfl r a ha).1.2 rfl

theorem minimal_exact (E : Anchored B h) (hh : 2 ≤ h) : Minimal Exact B h :=
  ⟨E.exactBasis,fun a ha r => (E.minimal hh).2 a ha r.basis⟩

theorem least (E : Anchored B h) (hh : 2 ≤ h) : ¬ Basis B (h-1) := by
  intro basis
  obtain ⟨n,⟨T,m,_,s⟩,p⟩ := (E.exactBasis.and (eventually_gt_atTop 0)).exists
  obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero (s := T)
    (by intro e; rw [e,Multiset.sum_zero] at s; omega)
  have := (E.required hh Set.Subset.rfl (by omega) basis a (m a ha)).2
  omega

end Anchored

end
end RichBasis.Threshold
