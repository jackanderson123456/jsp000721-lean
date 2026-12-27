import RichBasis.Wide.Scales

/-!
# Common boxes for the counting argument

An interval length floor(n/rate) works even in an arbitrarily
large gap between stages. In the mixed case we balance at N,
then let a single arm absorb the deficit.
-/

namespace RichBasis.Wide

open Finset Filter Powers
noncomputable section
variable {m : ℕ}

def width (m n : ℕ) := n / rate m

variable {n y p x k : ℕ}

theorem width_pay (m n : ℕ) : rate m * width m n ≤ n := Nat.mul_div_le _ _

theorem width_bound (m n : ℕ) : 100*(m+1)*(m+1)*width m n ≤ n :=
  (Nat.mul_le_mul_right _ (rate_lower m)).trans (width_pay _ _)

theorem width_small (m n : ℕ) : 100*(m*width m n) ≤ n ∧ 100*(m*(m*width m n)) ≤ n := by
  have h := width_bound m n
  constructor <;> linarith only [h,Nat.zero_le (width m n),Nat.zero_le (m*width m n),
    Nat.zero_le (m*(m*width m n))]

structure Balance (m n y p : ℕ) : Prop where
  hm : 2 ≤ m
  pos : 0 < n
  low : n ≤ 2*p
  high : p+m*width m n ≤ 2*n
  le : y ≤ p
  close : 4*(m*p) ≤ 4*(m*y)+n

namespace Balance

theorem free (h : Balance m n y p) (lo : p/m < x) (hi : x ≤ p/m+width m n) :
    n ≤ 5*(m*x) ∧ x ≤ n ∧ m*x ≤ p+m*width m n := by
  have hx := (Nat.div_lt_iff_lt_mul (show 0 < m by have := h.hm; omega)).mp lo
  rw [mul_comm x] at hx
  have up := Nat.mul_le_mul_left m hi
  rw [Nat.mul_add] at up
  have := Nat.mul_div_le p m
  have := h.low
  have := h.high
  have := Nat.mul_le_mul_right x h.hm
  omega

theorem pivot (h : Balance m n y p)
    (lo : (m-1)*(p/m+1) ≤ k) (hi : k ≤ (m-1)*(p/m+width m n)) :
    k ≤ y ∧ n ≤ 5*(m*(y-k)) ∧ y-k ≤ n ∧ m*(y-k)+m*p ≤ p+m*y := by
  have mp : 0 < m := by have := h.hm; omega
  have z : (m-1).succ = m := by omega
  have base : m*(p/m) ≤ p := Nat.mul_div_le _ _
  have past : p < m*(p/m+1) := by
    rw [mul_comm,Nat.div_lt_iff_lt_mul mp |>.symm]
    omega
  have low : m*p ≤ m*k+p := by
    have u := Nat.mul_le_mul_right p (show (m-1).succ = m from z).le
    have g := Nat.mul_le_mul_left (m-1) past.le
    have v := Nat.mul_le_mul_left m lo
    rw [mul_left_comm] at g
    have t : (m-1)*p + p = m*p := by rw [← Nat.succ_mul,z]
    omega
  have high : m*k+p ≤ m*p+m*(m*width m n) := by
    have v := Nat.mul_le_mul_left m hi
    rw [mul_left_comm,Nat.mul_add m,Nat.mul_add] at v
    have r := Nat.mul_le_mul_left (m-1) base
    have s := Nat.mul_le_mul_right (m*width m n) (show m-1 ≤ m by omega)
    have e : (m-1)*p+p = m*p := by rw [← Nat.succ_mul,z]
    omega
  have := h.low
  have := h.close
  have := h.le
  have := h.pos
  have := (width_small m n).2
  have le : k ≤ y := Nat.le_of_mul_le_mul_left (by omega : m*k ≤ m*y) mp
  have d : m*(y-k)+m*k = m*y := by rw [← Nat.mul_add,Nat.sub_add_cancel le]
  have := Nat.mul_le_mul_left m h.le
  have := Nat.mul_le_mul_right (y-k) h.hm
  have := h.high
  omega

end Balance

namespace Scales

variable (s : Scales m) {i a : ℕ}

theorem card_start (win : s.Window i n) (small : a ≤ 2*s.V i) :
    a ≤ n ∧ n ≤ 2*(n-a) ∧ 0 < n := by
  have := s.vpos i
  have := s.vu i
  have := win.1
  omega

theorem self_box (win : s.Window i n) (small : a ≤ 2*s.V i) :
    Balance m n (n-a) (n-a) := by
  obtain ⟨_,g,h⟩ := s.card_start win small
  have := (width_small m n).1
  exact ⟨s.hm,h,g,by omega,le_rfl,by omega⟩

theorem m2 (i : ℕ) : 1000000*(m*(m*s.U i)) ≤ s.N i := by
  have h : 1000*(m*s.U i) ≤ s.G i := by rw [s.geq]; omega
  have k := Nat.mul_le_mul_left m h
  rw [mul_left_comm m 1000] at k
  have := s.deq i
  have := s.dn i
  omega

theorem mixed_box (win : s.Window i n) (small : a ≤ 2*s.V i)
    (lo : s.N i ≤ n-a+200*(m*s.U i)) (hi : n-a ≤ s.N i) :
    Balance m n (n-a) (s.N i) := by
  obtain ⟨_,g,h⟩ := s.card_start win small
  have := (width_small m n).1
  have := s.un i
  have := s.geq i
  have := s.gd i
  have := s.dn i
  have := s.m2 i
  have t := Nat.mul_le_mul_left m lo
  rw [Nat.mul_add,Nat.mul_left_comm m 200] at t
  exact ⟨s.hm,h,by omega,by omega,hi,by omega⟩

theorem box_lower (win : s.Window i n) (lo : n ≤ 5*(m*x)) : s.V i ≤ x := by
  have := win.1
  have := s.ueq i
  exact Nat.le_of_mul_le_mul_left (by omega : m*s.V i ≤ m*x)
    (by have := s.hm; omega)

theorem far_high (far : 100*(m+1)*s.N i < n) (lo : n ≤ 5*(m*x)) :
    s.N i+10*s.U i ≤ x := by
  have := s.geq i
  have := s.gd i
  have := s.dn i
  rw [Nat.mul_assoc,Nat.succ_mul m] at far
  apply Nat.le_of_mul_le_mul_left _ (show 0 < m by have := s.hm; omega)
  rw [Nat.mul_add,Nat.mul_left_comm m 10]
  omega

end Scales

end
end RichBasis.Wide
