import RichBasis.Threshold.Supply

/-!
# Real powers imply the integral growth condition

One half of the excess exponent absorbs fixed constants and the
replacement of n by n+1. The other half supplies six powers of t.
-/

namespace RichBasis.Threshold

open Finset ComplexConjugate
noncomputable section

open Filter

variable {h n t D : ℕ} {A : Set ℕ} {δ c : ℝ}

private theorem extra (p : 0 < δ) (hd : 6 ≤ (D:ℝ)*δ) (le : t^D ≤ n) :
    (t:ℝ)^6 ≤ (n:ℝ)^δ := by
  by_cases z : t = 0
  · rw [z,Nat.cast_zero,zero_pow (by decide : 6 ≠ 0)]
    positivity
  have pt : (1:ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
  have t0 : (0:ℝ) ≤ t := Nat.cast_nonneg _
  calc
    _ = (t:ℝ)^(6:ℝ) := by norm_cast
    _ ≤ (t:ℝ)^((D:ℝ)*δ) := Real.rpow_le_rpow_of_exponent_le pt hd
    _ = ((t:ℝ)^D)^δ := Real.rpow_natCast_mul t0 _ _
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast le) p.le

private theorem power_comparison (d : ℕ) (p : 0 < δ) (hd : 6 ≤ (D:ℝ)*δ)
    (le : t^D ≤ n) (pn : 1 ≤ n) (big : 2^d ≤ c*(n:ℝ)^δ) :
    (t:ℝ)^6 * ((n:ℝ)+1)^d ≤ c*(n:ℝ)^((d:ℝ)+(δ+δ)) := by
  have on : (1:ℝ) ≤ n := by exact_mod_cast pn
  have nz : (0:ℝ) < n := zero_lt_one.trans_le on
  calc
    _ ≤ (n:ℝ)^δ * (2*n)^d := mul_le_mul (extra p hd le)
      (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by positivity)
    _ = (n:ℝ)^δ * (2^d*(n:ℝ)^d) := by rw [mul_pow]
    _ ≤ (n:ℝ)^δ * (c*(n:ℝ)^δ*(n:ℝ)^d) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right big (by positivity)) (by positivity)
    _ = _ := by rw [Real.rpow_add nz,Real.rpow_add nz,Real.rpow_natCast]; ring

/-- A fixed positive multiple and any fixed positive excess suffice. -/
theorem power_supply {ε : ℝ} (he : 0 < ε) (hc : 0 < c)
    (growth : ∀ᶠ n : ℕ in atTop,
      c*(n:ℝ)^(((h-2:ℕ):ℝ)+ε) ≤ ((allReps A h n).card:ℝ)) :
    ∃ D ≥ 1, ∃ N, Supply A h D N := by
  let δ := ε/2
  have p : 0 < δ := half_pos he
  obtain ⟨D,hd⟩ := exists_nat_gt (6/δ)
  have d : 6 < (D:ℝ)*δ := (div_lt_iff₀ p).mp hd
  have dp : 1 ≤ D := by
    by_contra! h
    rw [show D = 0 by omega,Nat.cast_zero,zero_mul] at d
    norm_num at d
  have high : Tendsto (fun n : ℕ => (n:ℝ)^δ) atTop atTop :=
    (tendsto_rpow_atTop p).comp tendsto_natCast_atTop_atTop
  have warm := tendsto_atTop.mp high ((2:ℝ)^(h-2)/c)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((growth.and warm).and (eventually_ge_atTop 1))
  refine ⟨D,dp,N,fun n hn t ht => ?_⟩
  obtain ⟨⟨g,b⟩,on⟩ := hN n hn
  have k := power_comparison (h-2) p d.le ht on ((div_le_iff₀' hc).mp b)
  rw [show δ+δ = ε by unfold δ; ring] at k
  exact_mod_cast k.trans g

end
end RichBasis.Threshold
