import RichBasis.Strict.Setup

/-!
# A uniform choice of parameters for a growing exponent
-/

namespace RichBasis.Strict

open Finset Threshold
noncomputable section
open scoped Classical


variable {h k U H Z N c J L X : ℕ}

theorem cubic_bound (n : ℕ) (hn : 10 ≤ n) : n^3 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have a : 10^2 ≤ n^2 := Nat.pow_le_pow_left hn _
    have b : n^2*10 ≤ n^2*n := Nat.mul_le_mul_left _ hn
    have d := Nat.mul_le_mul_left n hn
    rw [pow_succ 2]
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


private theorem fee_bound {b : ℝ} (hh : 1 ≤ h) (p : 10 ≤ N)
    (l : (c:ℝ)^h*b ≤ (↑(N^h):ℝ)^2) :
    (↑(c*N):ℝ)^h*b ≤ (2:ℝ)^(N^h) := by
  have s : N ≤ N^h := Nat.le_self_pow (by omega) _
  calc
    _ = ((c:ℝ)^h*b)*↑(N^h) := by push_cast; rw [mul_pow]; ring
    _ ≤ (↑(N^h) : ℝ)^2*↑(N^h) := mul_le_mul_of_nonneg_right l (by positivity)
    _ = (↑(N^h):ℝ)^3 := by ring
    _ ≤ _ := by exact_mod_cast cubic_bound _ (p.trans s)

/-- In the second potential we can afford X^h powers of U. This avoids
the need to keep the height of the tower fixed. -/
theorem scalable (hh : 2 ≤ h) (C : Arc h) (M : Type) [Fintype M]
    (p : 10 ≤ N) (pc : 1 ≤ c) (px : 1 ≤ X)
    (room : Z ≤ 2*X^h)
    (cap : (2:ℝ)^(4*X^h) ≤ gain (Threshold.factor 1 C.L)^(c^h))
    (lim : Screen.limit C (c*N) M ≤ (2:ℝ)^(N^h))
    (fee : (c:ℝ)^h*cost h C.L ≤ (↑(N^h):ℝ)^2)
    (costs : H * (h*h*c^(h-1)) ≤ X^h * N)
    (height : Z + Fintype.card (Kind h M)*c^h + 1 ≤ H) :
    N ≤ 2^(N^h) ∧ Tuning C M Z (2^(N^h)) (c*N) H := by
  let U : ℕ := 2^(N^h)
  have sh : N ≤ N^h := Nat.le_self_pow (by omega) _
  have l : N ≤ U := sh.trans ((Nat.le_self_pow (by decide : 3 ≠ 0) _).trans
    (cubic_bound _ (p.trans sh)))
  have two : 2 < U := by omega
  have ur : (2:ℝ) < U := by exact_mod_cast two
  have eq : (U:ℝ) = (2:ℝ)^(N^h) := by unfold U; push_cast; rfl
  have hp : 1 ≤ h := by omega
  change N ≤ U ∧ Tuning C M Z U (c*N) H
  refine ⟨l,two,Nat.mul_pos pc (by omega),by rw [eq]; exact lim,
    by rw [eq]; exact fee_bound hp p fee,?_,?_⟩
  · intro v hv
    apply lt_of_lt_of_le _ (pow_le_pow_right₀ (by linarith : 1 ≤ (U:ℝ)) height)
    apply room_power (J := Fintype.card (Kind h M)*c^h) (Z := Z)
      ur (by exact_mod_cast hv) (by positivity)
    rw [eq,← pow_mul,mul_pow]
    exact le_of_eq (congrArg (fun t : ℕ => (2:ℝ)^t) (by ring))
  · intro v hv
    have d : H * overlap h (c*N) ≤ X^h * N^h := by
      have z := Nat.mul_le_mul_right (N^(h-1)) costs
      rw [show N^h = N*N^(h-1) by rw [← pow_succ',Nat.sub_add_cancel hp]]
      simpa only [overlap,mul_pow,Nat.mul_assoc] using z
    have l' : (2:ℝ)^(H*overlap h (c*N)) ≤ (U:ℝ)^(X^h) := by
      rw [eq,← pow_mul,Nat.mul_comm (N^h)]
      exact pow_le_pow_right₀ (by norm_num) d
    refine (room_power (Z := Z) ur (by exact_mod_cast hv : (v:ℝ) ≤ (U:ℝ)^Z)
      (by positivity) l').trans_le ?_
    have u : 1 ≤ X^h := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
    apply le_trans (pow_le_pow_right₀ (by linarith : 1 ≤ (U:ℝ))
      (show Z + X^h + 1 ≤ 4*X^h by omega))
    rw [eq,← pow_mul,Nat.mul_comm (N^h),pow_mul (2:ℝ) (4*X^h),mul_pow,pow_mul _ (c^h) (N^h)]
    exact pow_le_pow_left₀ (by positivity) cap _

/-- Convenient interface for the first potential cost. -/
theorem screen_limit {C : Arc h} {M : Type} [Fintype M] (hh : 2 ≤ h)
    (cap : Threshold.factor h C.L ≤ 2^J)
    (large : J*Fintype.card (Kind h M)*(h*h*c^(h-1)) ≤ N) :
    Screen.limit C (c*N) M ≤ (2:ℝ)^(N^h) :=
  limited (factor_ge C.one) cap (by omega : 1 ≤ h) large

end
end RichBasis.Strict
