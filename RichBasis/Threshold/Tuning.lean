import RichBasis.Threshold.Select

/-!
# Choosing the number of colours and the size of the base

Write U = 2^(N^h) and k = cN. Full trials are on the scale N^h,
but each pattern interacts with only O(N^(h-1)) jobs. This single
power saving lets us handle any fixed polynomial number of targets.
-/

namespace RichBasis.Threshold

open Finset ComplexConjugate
noncomputable section

open scoped Classical

variable {h k U H Z N c J L : ℕ}

private theorem square_le (n : ℕ) (hn : 4 ≤ n) : n*n ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    nlinarith

private theorem small_overlap (hh : 1 ≤ h) (large : J*(h*h*c^(h-1)) ≤ N) :
    J * overlap h (c*N) ≤ N^h := by
  calc
    _ ≤ N * N^(h-1) := by
      simpa only [overlap,mul_pow,Nat.mul_assoc] using Nat.mul_le_mul_right (N^(h-1)) large
    _ = _ := by rw [← pow_succ',Nat.sub_add_cancel hh]

private theorem room_power {b v x : ℝ}
    (hb : 2 < b) (hv : v ≤ b^Z) (hn : 0 ≤ x) (hx : x ≤ b^J) :
    2*v*x < b^(Z+J+1) := by
  rw [pow_succ,pow_add]
  have bp : 0 < b := by linarith
  calc
    _ ≤ 2*b^Z*x := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hv (by norm_num)) hn
    _ ≤ 2*b^Z*b^J := mul_le_mul_of_nonneg_left hx (by positivity)
    _ = b^Z*b^J*2 := by ring
    _ < _ := mul_lt_mul_of_pos_left hb (by positivity)

private theorem limited {A : ℝ} (ha : 1 ≤ A) (cap : A ≤ 2^J)
    (hh : 1 ≤ h) (large : J*L*(h*h*c^(h-1)) ≤ N) :
    A^(L*overlap h (c*N)) ≤ (2:ℝ)^(N^h) := by
  refine (pow_le_pow_left₀ (by linarith : 0 ≤ A) cap _).trans ?_
  rw [← pow_mul,← Nat.mul_assoc]
  exact pow_le_pow_right₀ (by norm_num) (small_overlap hh large)

private theorem poly_cost {b : ℝ} (hh : 1 ≤ h) (big : 4 ≤ N)
    (large : (c:ℝ)^h*b ≤ N) :
    ((↑(c*N) : ℝ)^h*b) ≤ (2:ℝ)^(N^h) := by
  have hN : N ≤ N^h := Nat.le_self_pow (by omega) _
  calc
    _ = ((c:ℝ)^h*b)*↑(N^h) := by push_cast; rw [mul_pow]; ring
    _ ≤ (↑(N^h) : ℝ)*↑(N^h) := mul_le_mul_of_nonneg_right
      (large.trans (by exact_mod_cast hN)) (by positivity)
    _ ≤ _ := by exact_mod_cast square_le _ (big.trans hN)

structure Tuning {h : ℕ} (C : Arc h) (M : Type) [Fintype M] (Z U k H : ℕ) : Prop where
  two : 2 < U
  pos : 1 ≤ k
  lim : Screen.limit C k M ≤ (U:ℝ)
  fee : (k:ℝ)^h * cost h C.L ≤ (U:ℝ)
  rare : ∀ v : ℕ, v ≤ U^Z →
    2 * (v:ℝ) * 2^(Fintype.card (Kind h M)*k^h) < (U:ℝ)^H
  often : ∀ v : ℕ, v ≤ U^Z →
    2 * (v:ℝ) * 2^(H*overlap h k) < gain (factor 1 C.L)^(k^h)

theorem tune (hh : 1 ≤ h) (C : Arc h) (M : Type) [Fintype M] (Z W : ℕ) :
    ∃ U k H : ℕ, W ≤ U ∧ Tuning C M Z U k H := by
  let A := factor h C.L
  let G := gain (factor 1 C.L)
  have ha : 1 ≤ A := factor_ge C.one
  have hg : 1 < G := gain_gt (lt_of_lt_of_le zero_lt_one (factor_ge C.one))
  obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt A (by norm_num : (1:ℝ) < 2)
  obtain ⟨b,hb⟩ := pow_unbounded_of_one_lt ((2:ℝ)^(Z+2)) hg
  let c := b+1
  have hc : (2:ℝ)^(Z+2) ≤ G^(c^h) :=
    hb.le.trans (pow_le_pow_right₀ hg.le ((Nat.le_succ b).trans
      (Nat.le_self_pow (by omega) _)))
  let L := Fintype.card (Kind h M)
  let H := Z+L*c^h+1
  let a := h*h*c^(h-1)
  obtain ⟨w,hw⟩ := exists_nat_gt ((c:ℝ)^h * cost h C.L)
  let N := W + J*L*a + H*a + w + 4
  let U : ℕ := 2^(N^h)
  have big : 4 ≤ N := by unfold N; omega
  have sn : N ≤ N^h := Nat.le_self_pow (by omega) _
  have le : N ≤ U := sn.trans ((Nat.le_mul_of_pos_right _
    (by omega : 0 < N^h)).trans (square_le _ (big.trans sn)))
  have two : 2 < U := by omega
  have ur : (2:ℝ) < U := by exact_mod_cast two
  have eq : (U:ℝ) = (2:ℝ)^(N^h) := by unfold U; push_cast; rfl
  refine ⟨U,c*N,H,le_trans (by unfold N; omega) le,
    two,Nat.mul_pos (Nat.succ_pos _) (by omega),?_,?_,?_,?_⟩
  · rw [eq]
    exact limited ha hJ.le hh (by change J*L*a ≤ N; unfold N; omega)
  · rw [eq]
    exact poly_cost hh big (hw.le.trans (Nat.cast_le.mpr (by unfold N; omega)))
  · intro v hv
    apply room_power (J := L*c^h) (Z := Z) ur (by exact_mod_cast hv) (by positivity)
    rw [eq,← pow_mul,mul_pow,show N^h*(L*c^h) = L*(c^h*N^h) by ring]
  · intro v hv
    have d : H * overlap h (c*N) ≤ N^h := small_overlap hh
      (by change H*a ≤ N; unfold N; omega)
    have limit : (2:ℝ)^(H*overlap h (c*N)) ≤ (U:ℝ)^1 := by
      rw [pow_one,eq]
      exact pow_le_pow_right₀ (by norm_num) d
    refine (room_power (Z := Z) ur (by exact_mod_cast hv : (v:ℝ) ≤ (U:ℝ)^Z)
      (by positivity) limit).trans_le ?_
    rw [eq,← pow_mul,Nat.mul_comm (N^h),pow_mul,mul_pow,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hc _

end
end RichBasis.Threshold
