import RichBasis.Threshold.Arc

/-!
# Products on arcs and completion of a final position
-/

namespace RichBasis.Threshold

open Finset ComplexConjugate
noncomputable section

variable {h p : ℕ} [NeZero p] {I : Type*}

theorem close_product (s : Finset I) (z : I → ℂ) (u : ∀ i, ‖z i‖ = 1)
    {c : ℂ} (unit : ‖c‖ = 1) {δ : ℝ} (r : ∀ i ∈ s, ‖z i-c‖ ≤ δ) :
    ‖(∏ i ∈ s, z i) - c^s.card‖ ≤ s.card * δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have e := ih fun j hj => r j (mem_insert_of_mem hj)
    have b := r i (mem_insert_self i s)
    rw [prod_insert hi,card_insert_of_notMem hi,pow_succ,Nat.cast_add,Nat.cast_one]
    calc
      _ = ‖z i * ((∏ j ∈ s, z j) - c^s.card) + (z i-c)*c^s.card‖ := by
        congr 1
        ring
      _ ≤ _ := by
        apply (norm_add_le _ _).trans
        rw [norm_mul,norm_mul,u,norm_pow,unit,one_pow,one_mul,mul_one]
        linarith

namespace Arc

variable (C : Arc h)

def accepts (a : ZMod p) (t : ℤ) : Prop :=
  ‖wave a t-C.c‖ ≤ (h+1:ℕ)*C.σ

theorem prevents (a : ZMod p) (s : Finset I) (f : I → ℤ)
    (ns : 1 ≤ s.card) (hh : s.card ≤ h)
    (pass : ∀ i ∈ s, C.accepts a (f i)) : ∑ i ∈ s, f i ≠ 0 := by
  intro eq
  have e := close_product s (fun i => wave a (f i)) (fun _ => norm_wave _ _) C.unit pass
  rw [← wave_sum,eq,wave_zero,norm_sub_rev] at e
  apply (not_le_of_gt (C.sep _ ns hh))
  exact e.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh)
    (mul_nonneg (Nat.cast_nonneg _) C.pos.le))

theorem accepts_small (a : ZMod p) {t : ℤ} (h₀ : ‖wave a t-C.c‖ < C.σ) :
    C.accepts a t :=
  h₀.le.trans (le_mul_of_one_le_left C.pos.le (by exact_mod_cast Nat.succ_pos h))

theorem complete (a : ZMod p) (f : Fin h → ℤ) (i : Fin h)
    (near : ‖wave a (∑ j, f j) - C.c^h‖ < C.σ)
    (pass : ∀ j ≠ i, ‖wave a (f j)-C.c‖ < C.σ) :
    C.accepts a (f i) := by
  let s := (univ : Finset (Fin h)).erase i
  have size : s.card + 1 = h := by
    rw [show s = _ from rfl,card_erase_add_one (mem_univ _),card_univ,Fintype.card_fin]
  have e := close_product s (fun j => wave a (f j)) (fun _ => norm_wave _ _) C.unit
    (δ := C.σ) (fun j hj => (pass j (mem_erase.mp hj).1).le)
  let w := ∏ j ∈ s, wave a (f j)
  have p' : wave a (∑ j, f j) = wave a (f i) * w := by
    rw [wave_sum]
    exact (mul_prod_erase univ (fun j => wave a (f j)) (mem_univ i)).symm
  have t : C.c^h = C.c * C.c^s.card := by
    exact (congrArg (fun r => C.c^r) size.symm).trans (pow_succ' _ _)
  have hb : (s.card:ℝ) ≤ h := by exact_mod_cast (show s.card ≤ h by omega)
  unfold accepts
  calc
    _ = ‖wave a (f i)-C.c‖ * ‖C.c^s.card‖ := by rw [norm_pow,C.unit,one_pow,mul_one]
    _ = ‖wave a (f i) * (C.c^s.card-w) + (wave a (∑ j, f j) - C.c^h)‖ := by
      rw [← norm_mul,p',t]
      congr 1
      ring
    _ ≤ C.σ * s.card + C.σ := by
      apply (norm_add_le _ _).trans
      rw [norm_mul,norm_wave,one_mul,norm_sub_rev,mul_comm C.σ]
      exact add_le_add e near.le
    _ ≤ _ := by
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,mul_comm C.σ]
      exact add_le_add (mul_le_mul_of_nonneg_right hb C.pos.le) le_rfl

end Arc

end
end RichBasis.Threshold
