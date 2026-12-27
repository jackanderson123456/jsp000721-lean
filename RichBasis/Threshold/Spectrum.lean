import RichBasis.Threshold.Box

/-!
# A single multiplier on a finite family
-/

namespace RichBasis.Threshold

open Finset ComplexConjugate
noncomputable section

open scoped Classical

variable {I X : Type*} [Fintype I] [DecidableEq I]
  {s : Finset X} {J : Finset I} {L p : ℕ} [NeZero p]

def phase (a : ZMod p) (c : ℂ) (u : ℤ) : ℂ := wave a u * conj c

theorem phase_unit {c : ℂ} (hc : ‖c‖ = 1) (a : ZMod p) (u : ℤ) :
    ‖phase a c u‖ = 1 := by simp [phase,hc]

theorem phase_distance {c : ℂ} (hc : ‖c‖ = 1) (a : ZMod p) (u : ℤ) :
    ‖phase a c u - 1‖ = ‖wave a u - c‖ := by
  have e : c * conj c = 1 := by simp [Complex.mul_conj',hc]
  rw [show phase a c u - 1 = (wave a u-c) * conj c by rw [sub_mul,e]; rfl,
    norm_mul,Complex.norm_conj,hc,mul_one]

def tone (F : X → I → ℤ) (f : I → ℕ) (x : X) : ℤ :=
  ∑ i, (f i:ℤ) * F x i

def difference (F : X → I → ℤ) (f g : I → ℕ) (x : X) : ℤ :=
  tone F f x - tone F g x

omit [DecidableEq I] in
theorem mono_phase (a : ZMod p) (F : X → I → ℤ) (x : X)
    (f : I → ℕ) (c : ℂ) :
    monomial (fun i => phase a c (F x i)) f =
    monomial (fun _ => conj c) f * wave a (tone F f x) := by
  unfold monomial tone phase
  rw [wave_sum,← prod_mul_distrib]
  simp_rw [wave_nat,mul_pow]
  exact prod_congr rfl (fun _ _ => mul_comm _ _)

omit [DecidableEq I] in
theorem exponential (a : ZMod p) (F : X → I → ℤ)
    (f g : I → ℕ) {c : ℂ} (hc : ‖c‖ = 1) :
    ‖∑ x ∈ s, monomial (fun i => phase a c (F x i)) f *
        conj (monomial (fun i => phase a c (F x i)) g)‖ =
      ‖∑ x ∈ s, wave a (difference F f g x)‖ := by
  have factor (x : X) : monomial (fun i => phase a c (F x i)) f *
        conj (monomial (fun i => phase a c (F x i)) g) =
      (monomial (fun _ => conj c) f * conj (monomial (fun _ => conj c) g)) *
        wave a (difference F f g x) := by
    rw [mono_phase,mono_phase,map_mul,difference,← wave_prod]
    ring
  simp_rw [factor]
  rw [← mul_sum,norm_mul,norm_mul,Complex.norm_conj]
  have u (l : I → ℕ) : ‖monomial (fun _ => conj c) l‖ = 1 := by
    simp [monomial,norm_prod,norm_pow,hc]
  rw [u,u,one_mul,one_mul]

theorem words_mono {K : Finset I} (hl : 1 ≤ L) (h : K ⊆ J) :
    words K L ⊆ words J L := by
  intro f hf
  obtain ⟨a,b⟩ := mem_words.mp hf
  refine mem_words.mpr ⟨fun i hi => ?_,fun i hi => b i (fun u => hi (h u))⟩
  by_cases hk : i ∈ K
  · exact a i hk
  · rw [b i hk]; exact hl

def probes (J : Finset I) (L : ℕ) : Finset ((I → ℕ) × (I → ℕ)) :=
  ((words J L) ×ˢ (words J L)).filter fun e => e.1 ≠ e.2

theorem probes_card (hl : 1 ≤ L) :
    ((probes J L).card : ℝ) ≤ budget (Fintype.card I) L := by
  apply le_trans (Nat.cast_le.mpr (card_filter_le _ _))
  rw [card_product,words_card, Nat.cast_mul,Nat.cast_pow,← sq]
  exact pow_le_pow_left₀ (by positivity)
    (pow_le_pow_right₀ (by exact_mod_cast hl) (card_le_univ J)) 2

theorem mixing {c : ℂ} (hc : ‖c‖ = 1) (a : ZMod p) (F : X → I → ℤ)
    (hl : 1 ≤ L) (ok : ∀ e ∈ probes J L, ‖∑ x ∈ s, wave a (difference F e.1 e.2 x)‖ ≤
      (s.card:ℝ)/(2 * budget (Fintype.card I) L)) :
    mixed s (fun x i => phase a c (F x i)) J L := by
  intro K hK f hf g hg ne
  rw [exponential a F f g hc]
  exact ok (f,g) (mem_filter.mpr
    ⟨mem_product.mpr ⟨words_mono hl hK hf,words_mono hl hK hg⟩,ne⟩)

/-- The two hypotheses needed to apply the multiplier argument. -/
structure Spread (s : Finset X) (F : X → I → ℤ) (J : Finset I) (L p : ℕ) (D : ℝ) :
    Prop where
  small : ∀ e ∈ probes J L, ∀ x ∈ s, ∀ y ∈ s,
    (difference F e.1 e.2 x - difference F e.1 e.2 y).natAbs < p
  fibers : ∀ e ∈ probes J L, ∀ x ∈ s,
    ((s.filter fun y => difference F e.1 e.2 y = difference F e.1 e.2 x).card : ℝ) ≤ D

end
end RichBasis.Threshold
