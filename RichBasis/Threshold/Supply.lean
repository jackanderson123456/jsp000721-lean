import RichBasis.Threshold.Tuples

/-!
# A power surplus supplies the candidate families

The integral condition uses a single fixed exponent D. It will follow
from a lower bound with any fixed positive excess exponent.
-/

namespace RichBasis.Threshold

open Finset ComplexConjugate
noncomputable section

open scoped Classical

variable {h n R t N D : ℕ} {A : Set ℕ}

def Supply (A : Set ℕ) (h D N : ℕ) : Prop :=
  ∀ n ≥ N, ∀ t : ℕ, t^D ≤ n →
    t^6 * (n+1)^(h-2) ≤ (allReps A h n).card

private theorem recover_count {v w : ℕ} (ht : 2 ≤ t)
    (le : t^6 * v ≤ t * (w + t*v)) : t^4 * v ≤ w := by
  have pt : 0 < t := by omega
  have l : t^5 * v ≤ w + t*v := by
    apply Nat.le_of_mul_le_mul_left _ pt
    rwa [← mul_assoc,← pow_succ']
  have d : t^4+t ≤ t^5 := by
    have a : t ≤ t^4 := Nat.le_self_pow (by decide) _
    rw [pow_succ t 4]
    have := Nat.mul_le_mul_left (t^4) ht
    omega
  have b := Nat.mul_le_mul_right v d
  rw [add_mul] at b
  omega

theorem Supply.many (b : Supply A h D N) (hh : 2 ≤ h) (hn : N ≤ n)
    (tall : t^D ≤ n) (ht : h+1 ≤ t) (hr : h*(R+1) ≤ t) :
    t^4 * (n+1)^(h-2) ≤ (fresh A R h n).card := by
  apply recover_count (by omega)
  refine (b n hn t tall).trans ((padding_bound A h n).trans ?_)
  refine Nat.mul_le_mul ht ((prefix_loss A hh R n).trans ?_)
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hr) _

theorem Supply.obtain_tuple (b : Supply A h D N) (hh : 2 ≤ h) (hn : N ≤ n)
    (tall : t^D ≤ n) (ht : h+1 ≤ t) (hr : h*(R+1) ≤ t) :
    (fresh A R h n).Nonempty := by
  have pt : 0 < t := by omega
  exact card_pos.mp (lt_of_lt_of_le (by positivity) (b.many hh hn tall ht hr))

theorem Supply.exists_large (b : Supply A h D N) (hh : 2 ≤ h) (hn : N ≤ n)
    (tall : t^D ≤ n) (ht : h+1 ≤ t) (hl : 1 ≤ n) :
    ∃ z ∈ A, n < z ∧ z ≤ (h+1)*n := by
  have u : n ≤ (h+1)*n := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  obtain ⟨x,hx⟩ := b.obtain_tuple hh (hn.trans u) (tall.trans u) ht
    (by simpa using Nat.le_of_succ_le ht : h*(0+1) ≤ t)
  by_contra! no
  have ub (i) (_ : i ∈ (univ : Finset (Fin h))) : x i ≤ n := by
    by_contra! e
    exact (no _ ((mem_fresh.mp hx).1 i).1 (by omega)).not_ge
      ((fresh_sum _ _ _ _).bound hx i)
  have d := sum_le_card_nsmul univ x n ub
  rw [(mem_fresh.mp hx).2,card_univ,Fintype.card_fin,smul_eq_mul,Nat.add_mul,one_mul] at d
  omega

end
end RichBasis.Threshold
