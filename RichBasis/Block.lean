import RichBasis.Counting

/-!
# Local geometry

In one block the old set is known up to `P`. The letter `s` denotes the
old integer to be tested. The new target is `Y`. The two high intervals
begin at `B` and `B + 32D`; their common upper bound is `H = B + 48D`.
The identities for `Y + 1` are the reasons for these choices.
-/

namespace RichBasis

def C (k : ℕ) := 100 * (k+2)^3

theorem C_ge (k : ℕ) : 100 ≤ C k :=
  Nat.le_mul_of_pos_right _ (by positivity)

structure Block (k : ℕ) where
  s : ℕ
  P : ℕ
  M : ℕ
  Q : ℕ
  D : ℕ
  L : ℕ
  B : ℕ
  H : ℕ
  Y : ℕ
  hk : 1 ≤ k
  hs : 5 ≤ s
  sp : s ≤ P
  pm : P + 10 ≤ M
  hq : 1 ≤ Q
  hd : D = C k * (M * Q)
  hl : L = C k * D
  lb : 2 * L ≤ B
  hb : M ∣ B
  hh : H = B + 48 * D
  overlap : H + 2 * D ≤ 3 * L
  ylow : Y + 1 = k * H + 2 * L + D
  yhigh : Y + 1 = (k+1) * B + 40 * D

namespace Block

variable {k : ℕ} (b : Block k)

/-- Width of the left high interval. -/
def J := (k+2) * (b.M * b.Q)

def Good (x : ℕ) : Prop := x % b.M ≠ b.M - 1 ∧ x % b.M ≠ b.s

def Allowed (used : Prop) (x : ℕ) : Prop :=
  (x ≤ b.L ∧ x % b.M ≠ b.M - 1 ∧ (x % b.M = b.s → ¬used)) ∨
  (b.B ≤ x ∧ x ≤ b.B + b.J ∧ b.M ∣ x) ∨
  (b.B + 32 * b.D ≤ x ∧ x ≤ b.H ∧ (b.M ∣ x ∨ x % b.M = b.M - 1 - b.s))

/-- Agreement with the local rule, and a gap with no restrictions afterwards. -/
structure Fits (A : Set ℕ) : Prop where
  inside : ∀ {x}, b.P < x → x ≤ b.Y → (x ∈ A ↔ b.Allowed (b.s ∈ A) x)
  tail : ∀ {x}, b.Y < x → x ≤ C k * (b.Y+1) → x ∈ A

theorem sm : b.s + 10 ≤ b.M := by have := b.sp; have := b.pm; omega
theorem mpos : 0 < b.M := by have := b.pm; omega
theorem mq : b.M ≤ b.M * b.Q := Nat.le_mul_of_pos_right _ b.hq
theorem md : 100 * b.M ≤ b.D := by
  rw [b.hd]
  exact Nat.mul_le_mul (C_ge k) b.mq
theorem dpos : 0 < b.D := by have := b.md; have := b.mpos; omega
theorem dl : 100 * b.D ≤ b.L := by
  rw [b.hl]
  exact Nat.mul_le_mul_right _ (C_ge k)
theorem pL : b.P + 2 * b.M ≤ b.L := by
  have := b.pm; have := b.md; have := b.dl; omega
theorem hy : b.H < b.Y := by
  have := Nat.le_mul_of_pos_left b.H b.hk
  have := b.dpos
  have := b.dl
  have := b.ylow
  omega
theorem ly : b.L < b.Y := by
  have := b.lb; have := b.hh; have := b.hy; omega
theorem dmul : b.M ∣ b.D := by
  rw [b.hd]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
theorem hmul : b.M ∣ b.H := by
  rw [b.hh]
  exact dvd_add b.hb (dvd_mul_of_dvd_right b.dmul _)
theorem ymod : b.Y % b.M = b.M - 1 := by
  have hv : b.M ∣ b.Y + 1 := by
    rw [b.yhigh]
    exact dvd_add (dvd_mul_of_dvd_right b.hb _) (dvd_mul_of_dvd_right b.dmul _)
  have he := Nat.mod_eq_zero_of_dvd hv
  rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < b.M by have := b.pm; omega)] at he
  have ht := Nat.mod_lt b.Y b.mpos
  by_contra h
  rw [Nat.mod_eq_of_lt (by omega : b.Y % b.M + 1 < b.M)] at he
  omega

theorem jbound : (k+2)^2 * b.J ≤ b.D := by
  rw [b.hd, J, C]
  calc
    _ = (k+2)^3 * (b.M * b.Q) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide))

theorem jd : b.J ≤ b.D := le_trans (Nat.le_mul_of_pos_left _ (by positivity)) b.jbound

theorem kj : k * b.J ≤ b.D :=
  le_trans (Nat.mul_le_mul_right _ (show k ≤ (k+2)^2 by nlinarith)) b.jbound

variable {b} {A : Set ℕ}

theorem Fits.low (h : b.Fits A) {x} (hp : b.P < x) (hl : x ≤ b.L)
    (hg : b.Good x) : x ∈ A :=
  (h.inside hp (hl.trans b.ly.le)).mpr
    (.inl ⟨hl, hg.1, fun he => (hg.2 he).elim⟩)

theorem Fits.left (h : b.Fits A) {x} (hx : b.B ≤ x) (hu : x ≤ b.B + b.J)
    (hm : b.M ∣ x) : x ∈ A := by
  have := b.pL; have := b.lb; have := b.mpos; have := b.hy
  have := b.hh; have := b.jd
  exact (h.inside (by omega) (by omega)).mpr (.inr (.inl ⟨hx,hu,hm⟩))

theorem Fits.right (h : b.Fits A) {x} (hx : b.B + 32 * b.D ≤ x) (hu : x ≤ b.H)
    (hm : b.M ∣ x ∨ x % b.M = b.M - 1 - b.s) : x ∈ A := by
  have := b.pL; have := b.lb; have := b.mpos
  exact (h.inside (by omega) (hu.trans b.hy.le)).mpr (.inr (.inr ⟨hx,hu,hm⟩))

end Block

end RichBasis
