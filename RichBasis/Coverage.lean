import RichBasis.Bands
import RichBasis.Central
import RichBasis.Scale

/-!
# Uniform counts on a whole block
-/

namespace RichBasis.Block

variable {k : ℕ} {b : Block k} {A : Set ℕ}

private theorem scale_bound {n q a r G : ℕ} (hn : n ≤ a*q) (ha : a^k ≤ G)
    (hr : q^k ≤ r) : n^k ≤ G*r := by
  refine (Nat.pow_le_pow_left hn k).trans ?_
  rw [mul_pow]
  exact Nat.mul_le_mul ha hr

/-- In the early part of a block the lower bound is independent of the
modulus. Only later do we need the chosen size of the block. -/
theorem Fits.count {g : ℕ → ℕ} (fit : b.Fits A) (hr : b.Ready g)
    {n : ℕ} (h₁ : C k * (b.P+1) ≤ n) (h₂ : n ≤ C k * (b.Y+1))
    (hg : (2*C k)^k ≤ g n) :
    n^k ≤ g n * (reps {x | x ∈ A ∧ b.s ≤ x} (k+2) n).card := by
  by_cases hd : n ≤ b.D
  · apply scale_bound _ hg (b.small fit h₁ hd)
    have hc : 0 < C k := by have := C_ge k; omega
    have hp : 1 ≤ n / C k := by
      apply (Nat.le_div_iff_mul_le hc).mpr
      have := Nat.le_mul_of_pos_right (C k) (show 0 < b.P+1 by omega)
      omega
    have hs := Nat.mod_add_div n (C k)
    have hu := Nat.mod_lt n hc
    have hv := Nat.le_mul_of_pos_right (C k) hp
    rw [mul_assoc]
    omega
  · refine scale_bound (h₂.trans b.limit) (hr.2 n (by omega)) ?_
    change Many A k n b.s b.Q
    by_cases he : n+b.D ≤ k*b.H+2*b.L
    · exact b.middle fit (by omega) he
    by_cases hu : n ≤ b.Y+4*b.D
    · have := b.ylow
      exact fit.central (by omega) hu
    · exact fit.above (by omega) h₂

end RichBasis.Block
