import RichBasis.Avoid

/-!
# Free summands

We label the choices in all slots by a single integer. A gap between
successive labels allows small changes to avoid forbidden residues.
-/

namespace RichBasis.Block

open Finset

variable {k q : ℕ} (b : Block k)

def label (i : Fin k) (j : Fin q) : ℕ := i.val * q + j.val

theorem label_lt (i : Fin k) (j : Fin q) : label i j < k*q := by
  have := Nat.mul_le_mul_right q i.isLt
  rw [Nat.succ_mul] at this
  unfold label
  omega

private theorem label_strict {i u : Fin k} (hi : i.val < u.val) (j v : Fin q) :
    label i j < label u v := by
  have := Nat.mul_le_mul_right q hi
  rw [Nat.succ_mul] at this
  unfold label
  omega

theorem label_inj {i u : Fin k} {j v : Fin q} (he : label i j = label u v) :
    i = u ∧ j = v := by
  rcases lt_trichotomy i.val u.val with h|h|h
  · exact ((label_strict h j v).ne he).elim
  · have hi := Fin.ext h
    subst u
    exact ⟨rfl, Fin.ext (Nat.add_left_cancel he)⟩
  · exact ((label_strict h v j).ne he.symm).elim

def offset (i : Fin k) (j : Fin q) := b.M * (label i j + 1)

theorem offset_inj {i u : Fin k} {j v : Fin q}
    (he : b.offset i j = b.offset u v) : i = u ∧ j = v := by
  exact label_inj (Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left b.mpos he))

theorem offset_range (i : Fin k) (j : Fin q) :
    10 ≤ b.offset i j ∧ b.offset i j ≤ (k+2)*(b.M*q) := by
  constructor
  · have := Nat.le_mul_of_pos_right b.M (show 0 < label i j + 1 by omega)
    have := b.pm
    unfold offset
    omega
  · calc
      _ ≤ b.M * (k*q) := Nat.mul_le_mul_left _ (label_lt i j)
      _ = k*(b.M*q) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

noncomputable def below (t : ℕ) (i : Fin k) (j : Fin q) :=
  (b.pick (t - (2 * label i j + 12))).choose

theorem below_range {t W : ℕ} (hw : (k+2)*(12*q) ≤ W) (ht : W ≤ t)
    (i : Fin k) (j : Fin q) :
    b.Good (b.below t i j) ∧
    t ≤ b.below t i j + (2*label i j + 12) ∧
    b.below t i j + (2*label i j + 12) ≤ t+1 ∧
    b.below t i j + 10 ≤ t ∧ t ≤ b.below t i j + W := by
  have ha := (b.pick (t - (2 * label i j + 12))).choose_spec
  have hc := label_lt i j
  have hp := j.isLt
  rw [show (k+2)*(12*q) = 12*(k*q)+24*q by ring] at hw
  unfold below
  exact ⟨ha.2.2, by omega, by omega, by omega, by omega⟩

theorem below_inj {t W : ℕ} (hw : (k+2)*(12*q) ≤ W) (ht : W ≤ t)
    {i u : Fin k} {j v : Fin q} (he : b.below t i j = b.below t u v) :
    i = u ∧ j = v := by
  have h1 := b.below_range hw ht i j
  have h2 := b.below_range hw ht u v
  apply label_inj
  omega

/-- Slots choosing either low elements or high multiples of the modulus. -/
theorem slots {A : Set ℕ} (fit : b.Fits A) (S : Finset (Fin k)) {t W : ℕ}
    (hw : (k+2)*(12*q) ≤ W) (ht : b.P + W < t) (hu : t ≤ b.L)
    (hi : S.Nonempty → (k+2)*(b.M*q) ≤ W ∧ W ≤ b.D) :
    ∃ x : Fin k → Fin q → ℕ,
      (∀ i j, x i j ∈ A ∧ b.s ≤ x i j) ∧
      (∀ i j u v, x i j = x u v → i = u ∧ j = v) ∧
      (∀ i j, x i j < t ∨ b.L < x i j) ∧
      (∀ i j, x i j + 10 ≤ (if i ∈ S then b.H else t) ∧
        (if i ∈ S then b.H else t) ≤ x i j + W) := by
  let x (i : Fin k) (j : Fin q) :=
    if i ∈ S then b.H - b.offset i j else b.below t i j
  have hw' : W ≤ t := by omega
  have high {i : Fin k} (h : i ∈ S) (j : Fin q) :
      b.offset i j ≤ W ∧ b.B + 32*b.D ≤ b.H - b.offset i j ∧
      b.L < b.H - b.offset i j := by
    obtain ⟨hw₁,hw₂⟩ := hi ⟨i,h⟩
    have := b.offset_range i j
    have := b.hh; have := b.lb; have := b.dpos
    omega
  refine ⟨x,?_,?_,?_,?_⟩
  · intro i j
    have := b.sp; have := b.pL
    by_cases h : i ∈ S
    · rw [show x i j = b.H - b.offset i j from if_pos h]
      have hv := high h j
      exact ⟨fit.right hv.2.1 (Nat.sub_le _ _)
        (.inl (Nat.dvd_sub b.hmul (dvd_mul_right _ _))), by omega⟩
    · rw [show x i j = b.below t i j from if_neg h]
      have hv := b.below_range hw hw' i j
      exact ⟨fit.low (by omega) (by omega) hv.1,by omega⟩
  · intro i j u v he
    unfold x at he
    split_ifs at he with h g g
    · have := high h j; have := high g v
      have := b.dpos
      apply b.offset_inj
      omega
    · have := high h j; have := b.below_range hw hw' u v; omega
    · have := high g v; have := b.below_range hw hw' i j; omega
    · exact b.below_inj hw hw' he
  · intro i j
    unfold x
    split
    next h => exact .inr (high h j).2.2
    next => have := b.below_range hw hw' i j; omega
  · intro i j
    unfold x
    by_cases h : i ∈ S
    · rw [if_pos h, if_pos h]
      have := high h j; have := b.offset_range i j; omega
    · rw [if_neg h, if_neg h]
      exact (b.below_range hw hw' i j).2.2.2

end RichBasis.Block
