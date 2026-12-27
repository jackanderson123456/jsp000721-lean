import RichBasis.Block

/-!
# Avoiding the two excluded residue classes

In any three consecutive integers, at most one fails the low-row
residue test. Thus we can move two summands in opposite directions.
-/

namespace RichBasis.Block

variable {k : ℕ} (b : Block k)

private theorem separated {a d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 2)
    (ha : ¬b.Good a) : b.Good (a+d) := by
  have hs := b.hs
  have hm := b.sm
  unfold Good at *
  rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : d < b.M)]
  by_cases e : a % b.M = b.M-1
  · rw [e, Nat.mod_eq_sub_mod (by omega : b.M-1 + d ≥ b.M),
      Nat.mod_eq_of_lt (by omega : b.M-1 + d - b.M < b.M)]
    omega
  · rw [show a % b.M = b.s by omega, Nat.mod_eq_of_lt (by omega : b.s + d < b.M)]
    omega

theorem pick (a : ℕ) : ∃ x, a ≤ x ∧ x ≤ a+1 ∧ b.Good x := by
  by_cases h : b.Good a
  · exact ⟨a,by omega,by omega,h⟩
  · exact ⟨a+1,by omega,by omega,b.separated (d := 1) (by decide) (by decide) h⟩

private theorem some_two (x : ℕ) :
    (b.Good x ∧ b.Good (x+1)) ∨
    (b.Good x ∧ b.Good (x+2)) ∨
    (b.Good (x+1) ∧ b.Good (x+2)) := by
  by_cases h : b.Good x
  · by_cases h' : b.Good (x+1)
    · exact .inl ⟨h,h'⟩
    · exact .inr (.inl ⟨h,b.separated (d := 1) (by decide) (by decide) h'⟩)
  · exact .inr (.inr ⟨b.separated (d := 1) (by decide) (by decide) h,
                         b.separated (d := 2) (by decide) (by decide) h⟩)

theorem pair (t z : ℕ) (h : 10 ≤ z) :
    ∃ a c, t ≤ a ∧ a < c ∧ c ≤ t+z ∧ b.Good a ∧ b.Good c ∧ a + c = 2*t+z := by
  have h' := b.some_two (t+z-2)
  rw [show t+z-2+1 = t+z-1 by omega, show t+z-2+2 = t+z by omega] at h'
  have ha : b.Good t ∧ b.Good (t+z) ∨
      b.Good (t+1) ∧ b.Good (t+z-1) ∨
      b.Good (t+2) ∧ b.Good (t+z-2) := by
    rcases b.some_two t with ⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
      rcases h' with ⟨h₃,h₄⟩|⟨h₃,h₄⟩|⟨h₃,h₄⟩ <;> first
      | exact Or.inl ⟨by assumption,by assumption⟩
      | exact Or.inr (Or.inl ⟨by assumption,by assumption⟩)
      | exact Or.inr (Or.inr ⟨by assumption,by assumption⟩)
  rcases ha with h|h|h
  · exact ⟨t,t+z,by omega,by omega,by omega,h.1,h.2,by omega⟩
  · exact ⟨t+1,t+z-1,by omega,by omega,by omega,h.1,h.2,by omega⟩
  · exact ⟨t+2,t+z-2,by omega,by omega,by omega,h.1,h.2,by omega⟩

end RichBasis.Block
