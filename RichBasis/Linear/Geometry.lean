import RichBasis.Linear.Core

/-!
# The missing pairs and the shift away from a triple of label one
-/

namespace RichBasis.Linear

theorem local_dense {x j : ℕ} (hx : Dense x) (hi : x ≤ 3010 * scale j) :
    (x ≤ 1480 * scale j ∧
      (1100 * scale j ≤ x → x ≤ 1300 * scale j → col x ≠ 0)) ∨
    (1750 * scale j ≤ x ∧ x ≤ 1850 * scale j ∧ col x = 0) := by
  obtain ⟨i,h⟩ := hx
  have sp := scale_min j
  rcases lt_trichotomy i j with h'|rfl|h'
  · have e := scale_gap h'
    have hmax : x ≤ 5000000 * scale i := by rcases h with h|h|h <;> omega
    exact .inl ⟨by omega,by intro; omega⟩
  · rcases h with h|h|h
    · exact .inl h.2
    · exact .inr h
    · omega
  · have e := scale_gap h'
    rcases h with h|h|h <;> omega

theorem missing {x y j : ℕ} (hx : Dense x) (hy : Dense y)
    (lo : 2990 * scale j ≤ x+y) (hi : x+y ≤ 3010 * scale j) (hc : col (x+y) = 0) :
    False := by
  have sp := scale_min j
  rw [col_add] at hc
  have cx := col_lt x
  have cy := col_lt y
  rcases local_dense (j := j) hx (by omega) with a|a <;>
    rcases local_dense (j := j) hy (by omega) with b|b
  · omega
  · exact a.2 (by omega) (by omega) (by omega)
  · exact b.2 (by omega) (by omega) (by omega)
  · omega

/-- The only pin that can occur with two dense terms at this test. -/
theorem unique_pin {j i x y : ℕ} (hx : Dense x) (hy : Dense y)
    (he : pin i + (x+y) = test j) : i = j := by
  have sp := scale_min j
  rcases lt_trichotomy i j with h|h|h
  · have gap := scale_gap h
    have c : col (x+y) = 0 := by
      have eq := (test_data j).2
      rw [← he,col_add,(pin_data i).2] at eq
      have := col_lt (x+y)
      omega
    unfold pin test at he
    exact (missing (j := j) hx hy (by omega) (by omega) c).elim
  · exact h
  · have gap := scale_gap h
    unfold pin test at he
    omega

/-- The exceptional case after adding the anchor 286. -/
def Blocked (x : ℕ) : Prop :=
  ∃ a b c : ℕ, Wing a ∧ Wing b ∧ Wing c ∧ a+b+c = x+286

theorem wing_location {a j : ℕ} (ha : Wing a) (hi : a ≤ 5000000 * scale j) :
    ∃ k : ℕ, k*(1000 * scale j) ≤ a + 40 * scale j ∧
      a ≤ k*(1000 * scale j) + 40 * scale j := by
  obtain ⟨i,h⟩ := ha
  rcases lt_trichotomy i j with h'|rfl|h'
  · have := scale_gap h'
    exact ⟨0,by simp,by rw [zero_mul]; omega⟩
  · rcases h with h|h
    · exact ⟨1,by omega,by omega⟩
    · exact ⟨2,by omega,by omega⟩
  · have := scale_gap h'
    have sp := scale_min j
    omega

theorem block_location {x j : ℕ} (h : Blocked x) (hi : x ≤ 4000000 * scale j) :
    ∃ k : ℕ, k*(1000 * scale j) ≤ x + 121 * scale j ∧
      x ≤ k*(1000 * scale j) + 121 * scale j := by
  obtain ⟨a,b,c,ha,hb,hc,he⟩ := h
  have sp := scale_min j
  obtain ⟨u,hu⟩ := wing_location (j := j) ha (by omega)
  obtain ⟨v,hv⟩ := wing_location (j := j) hb (by omega)
  obtain ⟨w,hw⟩ := wing_location (j := j) hc (by omega)
  refine ⟨u+v+w,?_⟩
  rw [Nat.add_mul,Nat.add_mul]
  omega

/-- If an old pin leaves an exceptional remainder, the current pin
leaves a large, nonexceptional remainder. -/
theorem escape {n j p : ℕ} (lo : 400 * scale j ≤ n) (hi : n ≤ 4000000 * scale j)
    (small : p ≤ scale j) (bad : Blocked (n-p)) :
    scale j ≤ n - pin j ∧ ¬ Blocked (n - pin j) := by
  have sp := scale_min j
  obtain ⟨k,ka,kb⟩ := block_location (j := j) bad (by omega)
  have lk : 1 ≤ k := by
    by_contra! e
    have : k = 0 := by omega
    rw [this,zero_mul] at kb
    omega
  have big := Nat.mul_le_mul_right (1000 * scale j) lk
  rw [one_mul] at big
  have pe : pin j = 450 * scale j + 114 := rfl
  refine ⟨by omega,fun h => ?_⟩
  obtain ⟨u,ua,ub⟩ := block_location (j := j) h (by omega)
  rcases lt_or_ge u k with l|l
  · have c := Nat.mul_le_mul_right (1000 * scale j) (show u+1 ≤ k from l)
    rw [Nat.add_mul,one_mul] at c
    omega
  · have c := Nat.mul_le_mul_right (1000 * scale j) l
    omega

end RichBasis.Linear
