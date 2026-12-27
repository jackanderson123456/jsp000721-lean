import RichBasis.Wide.Escape

/-!
# Nonminimality for all three conventions
-/

namespace RichBasis.Wide

open Finset Filter Powers
noncomputable section
variable {m : ℕ}

open Size
open scoped Classical

namespace World
variable (w : World m)

theorem no_basis : ¬ ∃ B ⊆ w.A, Minimal Basis B (m+1) := by
  rintro ⟨B,sub,h,a⟩
  obtain ⟨p,hb,hp,r⟩ := w.delete (Layout.in_pad sub) (padded_iff.mp h)
  have inB := (Set.mem_insert_iff.mp hb).resolve_left hp.ne'
  have e : insert 0 B \ {p} = insert 0 (B \ {p}) := by
    ext x
    by_cases z : x = 0
    · subst x; simp [Ne.symm hp.ne']
    · simp [z]
  rw [e] at r
  exact a p inB (padded_iff.mpr r)

theorem no_exact : ¬ ∃ B ⊆ w.A, Minimal Exact B (m+1) := by
  rintro ⟨B,sub,h,a⟩
  obtain ⟨p,hb,_,r⟩ := w.delete (Layout.in_set sub) (exact_iff.mp h)
  exact a p hb (exact_iff.mpr r)

theorem no_distinct : ¬ ∃ B ⊆ w.A, Minimal Distinct B (m+1) := by
  rintro ⟨B,sub,h,a⟩
  obtain ⟨p,hb,_,r⟩ := w.delete (Layout.in_set sub) (distinct_iff.mp h)
  exact a p hb (distinct_iff.mpr r)

end World

end
end RichBasis.Wide
