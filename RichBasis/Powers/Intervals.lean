import RichBasis.Powers.Scales

/-!
# Intervals for the free coordinates and their pivot

The tick is a multiple of the common period. Its short length
also leaves enough room for the pivot after all free choices.
-/

namespace RichBasis.Powers

open Finset
noncomputable section
variable {m : ℕ}
variable {i n x : ℕ}

theorem order_tick (m i : ℕ) : m ≤ tick m i := by
  have u : 4*m+8 ∣ period m :=
    dvd_prod_of_mem modulus (mem_univ (.inl false : Site m))
  have h := Nat.le_of_dvd (period_pos m) u
  exact le_trans (by omega) (period_tick m i)

theorem small_safe (h : tick m i ≤ x) (u : x ≤ tick m i + tick m i) :
    Safe m x := by
  have a := slack_eq m i
  have b := slack_scale m i
  have c := scale_center m i
  have d : scale m i ≤ scale m (i+1) := scale_mono m (Nat.le_succ i)
  have e := Nat.mul_le_mul_left m u
  rw [Nat.mul_add] at e
  exact safe_local h (by omega) (.inl (by omega))

theorem low_box (hm : 2 ≤ m) (lo : 10*scale m i ≤ n)
    (hi : n ≤ 20*scale m (i+1)) (small : n + 4*slack m i ≤ center m i) :
    ∃ b, (∀ x, b < x → x ≤ b + tick m i → 0 < x ∧ Safe m x) ∧
      ∀ y, (m-1)*b ≤ y → y ≤ (m-1)*(b+tick m i) →
        y ≤ n ∧ 0 < n-y ∧ Safe m (n-y) := by
  let b := n/m
  have p : 0 < m := by omega
  have t := tick_pos m i
  have a := slack_eq m i
  have bnd := order_tick m i
  have s : scale m i = m*slack m i + slack m i := by
    rw [scale,Nat.add_mul,one_mul]
  have sl : slack m i ≤ b := by
    apply (Nat.le_div_iff_mul_le p).2
    rw [mul_comm]
    omega
  have div : m*b + n%m = n := Nat.div_add_mod n m
  have rem := Nat.mod_lt n p
  have bb : 2*b ≤ m*b := Nat.mul_le_mul_right _ hm
  have safe (x : ℕ) (h : tick m i ≤ x) (u : x ≤ b + tick m i) : 0 < x ∧ Safe m x := by
    have e := Nat.mul_le_mul_left m u
    rw [Nat.mul_add] at e
    exact ⟨by omega,safe_local h (by omega) (.inl (by omega))⟩
  refine ⟨b,fun x h u => safe x (by omega) u,?_⟩
  intro y l u
  rw [Nat.mul_add] at u
  have e : (m-1)*b + b = m*b := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one,Nat.sub_add_cancel p]
  have v := Nat.mul_le_mul_right (tick m i) (Nat.sub_le m 1)
  exact ⟨by omega,safe _ (by omega) (by omega)⟩

theorem high_box (lo : 10*scale m i ≤ n) (hi : n ≤ 20*scale m (i+1))
    {y : ℕ} (u : y ≤ (m-1)*(tick m i + tick m i)) :
    y ≤ n ∧ 0 < n-y ∧ (center m i + 4*slack m i ≤ n → Safe m (n-y)) := by
  have t := tick_pos m i
  have a := slack_eq m i
  have b := slack_scale m i
  have v := Nat.mul_le_mul_right (tick m i) (Nat.sub_le m 1)
  rw [Nat.mul_add] at u
  exact ⟨by omega,by omega,fun _ => safe_local (i := i) (by omega) (by omega) (.inr (by omega))⟩

theorem packet_box (hm : 2 ≤ m)
    (lo : center m i ≤ n + 5*slack m i) (hi : n ≤ center m i + 5*slack m i)
    {a y : ℕ} (al : 100*scale m i < a) (au : a ≤ 100*scale m i + tick m i)
    (yl : (m-1)*(100*scale m i) ≤ y)
    (yu : y ≤ (m-1)*(100*scale m i + tick m i)) :
    y ≤ n-a ∧ 0 < (n-a)-y ∧ Band m ((n-a)-y) := by
  have e : center m i = (m-1)*(100*scale m i) + 200*scale m i := by
    have t : m+1 = m-1+2 := by omega
    unfold center
    rw [t]
    ring
  rw [Nat.mul_add] at yu
  have b := slack_scale m i
  have s := scale_pos m i
  have t := slack_eq m i
  have v := Nat.mul_le_mul_right (tick m i) (Nat.sub_le m 1)
  exact ⟨by omega,by omega,i,by omega,by omega⟩

end
end RichBasis.Powers
