import RichBasis.Rising.Delay
import RichBasis.Rising.Supply

/-!
# Polynomial bounds for the logarithm of the next scale
-/

namespace RichBasis.Rising

open Finset Filter Powers
open Wide hiding World Layout Plan Block
open Wide.Size
open scoped Classical
noncomputable section
variable {m : ℕ}

namespace Design
variable (P : Design m)

theorem stop_bound {i : ℕ} (p : 5 ≤ i) (b : 2*(m+1)+2 ≤ i) (u : Fintype.card P.Kind ≤ i) :
    P.stop (i+1)+1 ≤ (i+3)^7 := by
  have h (j) (hj : j ∈ range (i+2)) :
      Fintype.card (P.Units j) + 1 ≤ (i+3)^6 := by
    have k : Fintype.card P.Kind ≤ (i+3)^1 := by rw [pow_one]; omega
    have f : cap m j ≤ (i+3)^4 :=
      cap_power (by omega) (by omega) (by have := mem_range.mp hj; omega)
    change Fintype.card (P.Kind × Fin (cap m j)) + 1 ≤ _
    rw [Fintype.card_prod,Fintype.card_fin]
    exact add_power (by omega) (mul_power k f) (show 1 ≤ (i+3)^0 by simp)
      (by decide) (by decide)
  rw [← P.start_succ,start]
  apply (sum_le_sum h).trans
  rw [sum_const,card_range,smul_eq_mul]
  exact mul_power (a := 1) (by rw [pow_one]; omega) (le_refl ((i+3)^6))

end Design

open Design
namespace Site
variable (w : Site m)
variable {i j n t : ℕ}

theorem next_scale (h : w.controlled) :
    ∀ᶠ i : ℕ in atTop, w.s.U (i+1) ≤ (i+3)^((i+3)^8) := by
  obtain ⟨D,p,upper⟩ := h
  apply (eventually_ge_atTop (D+5+(2*(m+1)+2)+Fintype.card w.P.Kind+Wide.factor m)).mono
  intro i hi
  have g := w.P.stop_bound (i := i) (by omega) (by omega) (by omega)
  have a := (upper (i+1)).trans ((Nat.pow_le_pow_left (show D ≤ i+3 by omega) _).trans
    (Nat.pow_le_pow_right (by omega) g))
  have b : Wide.factor m ≤ (i+3)^1 := by rw [pow_one]; omega
  have z : 1+(i+3)^7 ≤ (i+3)^8 := by
    have q : 1 ≤ (i+3)^7 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have f := Nat.mul_le_mul_left ((i+3)^7) (show 2 ≤ i+3 by omega)
    rw [show (i+3)^8 = (i+3)^7 * (i+3) from pow_succ _ _]
    omega
  exact (mul_power b a).trans (Nat.pow_le_pow_right (by omega) z)

/-- Sufficiently many copies in every window, with a bound on scheduling delay. -/
theorem supply_rate :
    ∀ᶠ i : ℕ in atTop, ∃ t : ℕ, 5 ≤ t ∧ t ≤ i ∧ i+3 ≤ t^(100*t) ∧ w.world.Store i t := by
  let n := 5+(2*(m+1)+2)+Fintype.card w.P.Stem
  apply ((eventually_ge_atTop n).and (w.P.late n)).mono
  rintro i ⟨hi,a⟩
  cases e : w.P.run i with
  | none =>
    have p : 5 ≤ i := by unfold n at hi; omega
    have d : i+3 ≤ i^(100*i) := by
      have y : i+3 ≤ i^2 := by nlinarith
      exact y.trans (Nat.pow_le_pow_right (by omega) (by omega))
    exact ⟨i,p,le_rfl,d,w.stored le_rfl (fun b g => by rw [e] at g; contradiction)⟩
  | some b =>
    have q := a b e
    unfold n at q
    have p : 5 ≤ w.P.source b.1 := by omega
    have g := (w.P.run_info e).2.1
    have l : w.P.source b.1 ≤ i := by have := w.P.source_le b.1; omega
    refine ⟨_,p,l,w.P.delay_bound e p (by omega) (by omega) le_rfl,w.stored l ?_⟩
    intro c f
    rw [Option.some.inj (f.symm.trans e)]

end Site

end
end RichBasis.Rising
