import RichBasis.Strict.Scale

/-!
# Choosing the base, number of colours and failure budget together
-/

namespace RichBasis.Strict

open Finset Threshold
noncomputable section
open scoped Classical


variable {h X D Z : ℕ}

/-- K is fixed before X. The bound on the ratio between target
and prefix sizes can grow with X. -/
theorem choose_cost (hh : 2 ≤ h) (C : Arc h) (M : Type) [Fintype M] :
    ∃ K : ℕ, 10 ≤ K ∧ ∀ X : ℕ, 1 ≤ X → ∀ Z ≤ 2*X^h,
      let N := K*X^(h-1)
      N ≤ 2^(N^h) ∧ ∃ k H, Tuning C M Z (2^(N^h)) k H := by
  let G := gain (Threshold.factor 1 C.L)
  have hg : 1 < G := gain_gt (lt_of_lt_of_le zero_lt_one (factor_ge C.one))
  obtain ⟨b,hb⟩ := pow_unbounded_of_one_lt ((2:ℝ)^4) hg
  let d := b+1
  have hp : 1 ≤ d := Nat.succ_pos _
  have dh : (2:ℝ)^4 ≤ G^(d^h) := hb.le.trans (pow_le_pow_right₀ hg.le
    ((Nat.le_succ b).trans (Nat.le_self_pow (by omega) _)))
  obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt (Threshold.factor h C.L) (by norm_num : (1:ℝ) < 2)
  let L := Fintype.card (Kind h M)
  let B := 3 + L*d^h
  let a := h*h*d^(h-1)
  obtain ⟨w,hw⟩ := exists_nat_gt ((d:ℝ)^h * cost h C.L)
  let K := 10 + J*L*a + B*a + w
  have pk : 10 ≤ K := by unfold K; omega
  refine ⟨K,pk,?_⟩
  intro X x Z z N
  let c := d*X
  let H := B*X^h
  have y : 1 ≤ X^(h-1) := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
  have kn : K ≤ N := Nat.le_mul_of_pos_right _ y
  have xn : X ≤ N := (Nat.le_self_pow (by omega : h-1 ≠ 0) X).trans
    (Nat.le_mul_of_pos_left _ (by omega))
  have cap : (2:ℝ)^(4*X^h) ≤ G^(c^h) := by
    rw [pow_mul,show c^h = d^h*X^h from mul_pow _ _ _,pow_mul G (d^h) (X^h)]
    exact pow_le_pow_left₀ (by positivity) dh _
  have a' : h*h*c^(h-1) = a*X^(h-1) := by
    unfold a c
    rw [mul_pow]; ring
  have lim : Screen.limit C (c*N) M ≤ (2:ℝ)^(N^h) := by
    apply screen_limit hh hJ.le
    rw [a',← mul_assoc]
    exact Nat.mul_le_mul_right _ (by change J*L*a ≤ K; unfold K; omega)
  have fee : (c:ℝ)^h*cost h C.L ≤ (↑(N^h):ℝ)^2 := by
    have k : (d:ℝ)^h*cost h C.L ≤ ↑(N^h) := hw.le.trans (Nat.cast_le.mpr
      ((show w ≤ K by unfold K; omega).trans (kn.trans (Nat.le_self_pow (by omega) _))))
    have j : (↑(X^h):ℝ) ≤ ↑(N^h) := Nat.cast_le.mpr (Nat.pow_le_pow_left xn _)
    calc
      _ = (↑(X^h):ℝ) * ((d:ℝ)^h*cost h C.L) := by unfold c; push_cast; rw [mul_pow]; ring
      _ ≤ (↑(N^h):ℝ)*↑(N^h) := mul_le_mul j k
        (mul_nonneg (by positivity) (cost_pos C.one).le) (by positivity)
      _ = _ := by rw [sq]
  have costs : H * (h*h*c^(h-1)) ≤ X^h * N := by
    rw [a']
    calc
      _ = X^h * ((B*a)*X^(h-1)) := by unfold H; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (show B*a ≤ K by unfold K; omega))
  have height : Z + L*c^h + 1 ≤ H := by
    have p : 1 ≤ X^h := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
    unfold H B c
    rw [mul_pow,add_mul,← mul_assoc]
    omega
  obtain ⟨l,t⟩ := scalable hh C M (pk.trans kn) (Nat.mul_pos hp x) x z cap lim fee costs height
  exact ⟨l,c*N,H,t⟩

end
end RichBasis.Strict
