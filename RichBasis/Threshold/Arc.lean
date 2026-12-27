import RichBasis.Threshold.Multiplier

/-!
# An arc disjoint from the identity after up to h factors
-/

namespace RichBasis.Threshold

open Finset ComplexConjugate
noncomputable section

open scoped Classical

variable {p L h : ℕ} [NeZero p]

theorem favorable {c : ℂ} {σ : ℝ} (hc : ‖c‖ = 1) (hs : 0 < σ)
    (hl : 1 ≤ L) (large : 8 * (2/σ)^2 ≤ (L:ℝ)) {t : ℤ}
    (nt : t ≠ 0) (small : L * t.natAbs < p) :
    (p:ℝ) ≤ factor 1 L * (((univ : Finset (ZMod p)).filter
      fun a => ‖wave a t-c‖ < σ).card : ℝ) := by
  let z : ZMod p → Fin 1 → ℂ := fun a _ => phase a c t
  have mix : mixed univ z univ L := by
    intro K _ f hf g hg ne
    have n : f 0 ≠ g 0 := by
      intro e
      exact ne (funext (fun i => by rw [Subsingleton.elim i 0]; exact e))
    have h₁ := (mem_words.mp (words_mono hl (subset_univ K) hf)).1 0 (mem_univ _)
    have h₂ := (mem_words.mp (words_mono hl (subset_univ K) hg)).1 0 (mem_univ _)
    have nt' : ((f 0:ℤ)*t - g 0*t) ≠ 0 := by
      rw [← sub_mul]
      exact mul_ne_zero (by omega) nt
    have sm : ((f 0:ℤ)*t - g 0*t).natAbs < p := by
      rw [← sub_mul,Int.natAbs_mul]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) small
    have e (a : ZMod p) : monomial (z a) f * conj (monomial (z a) g) =
        ((conj c)^(f 0) * conj ((conj c)^(g 0))) *
          wave a ((f 0:ℤ)*t-g 0*t) := by
      unfold monomial z phase
      rw [Fin.prod_univ_one,Fin.prod_univ_one,← wave_prod,wave_nat,wave_nat,
        mul_pow,mul_pow,map_mul]
      ring
    simp_rw [e]
    rw [← mul_sum,orthogonal sm,if_neg nt',mul_zero,norm_zero]
    have := budget_pos (d := Fintype.card (Fin 1)) hl
    positivity
  have h := box_count hl (fun a _ => phase_unit hc a t) mix hs
    (by simpa using large)
  simpa [box,z,phase_distance hc,ZMod.card,factor] using h

structure Arc (h : ℕ) where
  c : ℂ
  σ : ℝ
  L : ℕ
  unit : ‖c‖ = 1
  pos : 0 < σ
  one : 1 ≤ L
  width : 8 * (2/σ)^2 * (h+1:ℕ) ≤ (L:ℝ)
  sep : ∀ r : ℕ, 1 ≤ r → r ≤ h → (h:ℝ)*((h+1:ℕ)*σ) < ‖c^r-1‖

theorem arc_exists (h : ℕ) (hh : 1 ≤ h) : Nonempty (Arc h) := by
  let c := Complex.exp (2 * ↑Real.pi * Complex.I / (↑(h+1:ℕ)))
  have root : IsPrimitiveRoot c (h+1) := Complex.isPrimitiveRoot_exp _ (by omega)
  have unit : ‖c‖ = 1 := by
    have e : ‖c‖ ^ (h+1) = 1 := by rw [← norm_pow,root.pow_eq_one,norm_one]
    exact (pow_left_strictMonoOn₀ (by omega : h+1 ≠ 0)).injOn
      (norm_nonneg c) (by norm_num) (by rwa [one_pow])
  obtain ⟨r,hr,hm⟩ := exists_min_image (Icc 1 h) (fun i => ‖c^i-1‖)
    ⟨1,mem_Icc.mpr ⟨le_rfl,hh⟩⟩
  obtain ⟨u,v⟩ := mem_Icc.mp hr
  have d : 0 < ‖c^r-1‖ := norm_pos_iff.mpr
    (sub_ne_zero.mpr (root.pow_ne_one_of_pos_of_lt (by omega) (by omega)))
  have hp : (0:ℝ) < h := by exact_mod_cast (show 0 < h from hh)
  let σ := ‖c^r-1‖/(2*h*(h+1:ℕ))
  have pos : 0 < σ := by unfold σ; positivity
  obtain ⟨l,hl⟩ := exists_nat_gt (8 * (2/σ)^2 * (h+1:ℕ))
  refine ⟨⟨c,σ,l+1,unit,pos,by omega,by push_cast at *; linarith,?_⟩⟩
  intro k hk h'
  apply lt_of_lt_of_le _ (hm k (mem_Icc.mpr ⟨hk,h'⟩))
  calc
    _ = ‖c^r-1‖/2 := by unfold σ; field_simp
    _ < _ := half_lt_self d

end
end RichBasis.Threshold
