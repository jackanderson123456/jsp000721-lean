import RichBasis.Block
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Tendsto

/-!
# Choice of scales

Fix a loss function `g` tending to infinity, with no monotonicity assumption.
After fixing the old prefix and the modulus, the number of choices per
slot can be made as large as desired. This is what allows an arbitrary loss.
-/

namespace RichBasis

open Filter

def factor (k M : ℕ) := C k * ((3*k+3)*C k*(C k*M))

namespace Block

variable {k : ℕ} (b : Block k)

def Ready (g : ℕ → ℕ) : Prop :=
  C k * (b.P+1) + 10 ≤ b.M ∧ ∀ n, b.D ≤ n → factor k b.M ^ k ≤ g n

theorem py : b.P < b.Y := by have := b.pL; have := b.ly; omega

theorem limit : C k * (b.Y+1) ≤ factor k b.M * b.Q := by
  have hh : b.H ≤ 3*b.L := by have := b.overlap; omega
  have h : b.Y+1 ≤ (3*k+3)*b.L := by
    rw [b.ylow]
    have e : k * b.H ≤ 3 * k * b.L := by
      rw [mul_assoc, mul_left_comm]
      exact Nat.mul_le_mul_left k (by simpa [mul_comm] using hh)
    rw [Nat.add_mul]
    have := b.dl
    omega
  refine (Nat.mul_le_mul_left (C k) h).trans (le_of_eq ?_)
  rw [b.hl,b.hd]
  unfold factor
  ring

theorem exists_ready (hk : 1 ≤ k) {s P : ℕ} (hs : 5 ≤ s) (hsp : s ≤ P)
    {g : ℕ → ℕ} (hg : Tendsto g atTop atTop) :
    ∃ b : Block k, b.s = s ∧ b.P = P ∧ b.Ready g := by
  let M := C k * (P+1) + 10
  have hc := C_ge k
  have hp : P + 10 ≤ M := by
    have := Nat.le_mul_of_pos_left (P+1) (by omega : 0 < C k)
    unfold M
    omega
  obtain ⟨t,ht⟩ := eventually_atTop.mp (tendsto_atTop.mp hg (factor k M ^ k))
  let Q := t+1
  let D := C k * (M*Q)
  let L := C k * D
  let B := 2*L + 48*(k-1)*D + 9*D
  let H := B+48*D
  let Y := k*H + 2*L + D - 1
  have hd : Q ≤ D :=
    (Nat.le_mul_of_pos_left Q (by omega : 0 < M)).trans
      (Nat.le_mul_of_pos_left _ (by omega : 0 < C k))
  have hd' : 0 < D := lt_of_lt_of_le (Nat.succ_pos t) hd
  have hB : M ∣ B := by
    have dm : M ∣ D := dvd_mul_of_dvd_right (dvd_mul_right M Q) _
    have lm : M ∣ L := dvd_mul_of_dvd_right dm _
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right lm _) (dvd_mul_of_dvd_right dm _))
      (dvd_mul_of_dvd_right dm _)
  have hL : (48*k+11)*D ≤ L := by
    apply Nat.mul_le_mul_right
    unfold C
    ring_nf
    omega
  have he : H = 2*L + 48*k*D + 9*D := by
    have h₀ : (k-1)*D + D = k*D := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
    unfold H B
    rw [mul_assoc 48 (k-1), mul_assoc 48 k]
    omega
  have ho : H+2*D ≤ 3*L := by rw [Nat.add_mul] at hL; omega
  have hy : Y+1 = k*H+2*L+D := by unfold Y; omega
  have hy' : Y+1 = (k+1)*B+40*D := by
    have e : B+48*D = 2*L+48*k*D+9*D := he
    rw [hy]
    change k*(B+48*D)+2*L+D = _
    rw [Nat.mul_add, show k*(48*D) = 48*k*D by ring, Nat.add_mul]
    omega
  let b : Block k :=
    ⟨s,P,M,Q,D,L,B,H,Y,hk,hs,hsp,hp,Nat.succ_pos _,rfl,rfl,
     by unfold B; omega,hB,rfl,ho,hy,hy'⟩
  exact ⟨b,rfl,rfl,le_rfl,fun n hn => ht n ((Nat.le_succ t).trans (hd.trans hn))⟩

end Block

end RichBasis
