import RichBasis.Powers.Digits
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Filter.AtTopBot.Tendsto

/-!
# Scales and the exceptional intervals

At each stage the central value is (m+1) times the centre of
the band. The next tick is exactly twice the central value.
All the stages use the same ratio.
-/

namespace RichBasis.Powers

open Finset
noncomputable section
variable {m : ℕ}
variable {i j x : ℕ}

def jump (m : ℕ) := 2000*(m+1)*(m+1)*(m+1)
def quota (m i : ℕ) := jump m ^ i
def tick (m i : ℕ) := period m * quota m i
def slack (m i : ℕ) := 10*((m+1)*tick m i)
def scale (m i : ℕ) := (m+1)*slack m i
def center (m i : ℕ) := 100*((m+1)*scale m i)

theorem quota_pos (m i : ℕ) : 0 < quota m i := by unfold quota jump; positivity
theorem tick_pos (m i : ℕ) : 0 < tick m i := Nat.mul_pos (period_pos _) (quota_pos _ _)
theorem period_tick (m i : ℕ) : period m ≤ tick m i :=
  Nat.le_mul_of_pos_right _ (quota_pos _ _)
theorem slack_eq (m i : ℕ) : slack m i = 10*(m*tick m i + tick m i) := by
  rw [slack,Nat.add_mul m,one_mul]
theorem tick_slack (m i : ℕ) : tick m i ≤ slack m i := by rw [slack_eq]; omega
theorem slack_pos (m i : ℕ) : 0 < slack m i := (tick_pos m i).trans_le (tick_slack m i)
theorem slack_scale (m i : ℕ) : slack m i ≤ scale m i :=
  Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
theorem scale_pos (m i : ℕ) : 0 < scale m i := (slack_pos m i).trans_le (slack_scale m i)
theorem scale_center (m i : ℕ) : 100*scale m i ≤ center m i :=
  Nat.mul_le_mul_left 100 (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem tick_succ (m i : ℕ) : tick m (i+1) = 2*center m i := by
  unfold center scale slack tick quota jump
  rw [pow_succ]
  ring

theorem tick_strict (m : ℕ) : StrictMono (tick m) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [tick_succ]
  have := tick_pos m i
  have := tick_slack m i
  have := slack_scale m i
  have := scale_center m i
  omega

theorem tick_far (m : ℕ) (h : i < j) : 2*center m i ≤ tick m j :=
  (tick_succ m i).symm.le.trans ((tick_strict m).monotone h)

theorem tick_large (m i : ℕ) : i ≤ tick m i := (tick_strict m).id_le i
theorem scale_large (m i : ℕ) : i ≤ scale m i :=
  (tick_large m i).trans ((tick_slack m i).trans (slack_scale m i))

theorem scale_mono (m : ℕ) : Monotone (scale m) := fun _ _ h =>
  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ ((tick_strict m).monotone h)))

theorem scale_far (m : ℕ) (h : i < j) : 2*center m i ≤ scale m j :=
  (tick_far m h).trans ((tick_slack m _).trans (slack_scale m _))

def Window (m i x : ℕ) : Prop := 20*scale m i ≤ x ∧ x ≤ 20*scale m (i+1)

open Filter in
theorem windows (m l : ℕ) : ∀ᶠ n : ℕ in atTop, ∃ i ≥ l, Window m i n := by
  apply (eventually_ge_atTop (20*scale m l)).mono
  intro n hn
  have h : ∃ k, n < 20*scale m k := ⟨n+1, by have := scale_large m (n+1); omega⟩
  have hu := Nat.find_spec h
  have hl : l < Nat.find h := by
    by_contra! e
    have := scale_mono m e
    omega
  match e : Nat.find h with
  | 0 => omega
  | i+1 =>
    have low := Nat.find_min h (show i < Nat.find h by omega)
    rw [e] at hu
    exact ⟨i,by omega,by omega,hu.le⟩

def price (m : ℕ) := 20*((m+1)*(10*((m+1)*(period m*jump m))))

theorem price_bound (w : Window m i x) : x ≤ price m * quota m i := by
  apply w.2.trans
  apply le_of_eq
  unfold price scale slack tick quota
  rw [pow_succ]
  ring

theorem price_pos (m : ℕ) : 0 < price m := by
  have := period_pos m
  unfold price jump
  positivity

def Safe (m x : ℕ) : Prop := ∀ i,
  m*x + 2*slack m i ≤ center m i ∨ center m i + 2*slack m i ≤ x

def Band (m x : ℕ) : Prop := ∃ i,
  100*scale m i ≤ x + 6*slack m i ∧ x ≤ 100*scale m i + 6*slack m i

theorem safe_local (lo : tick m i ≤ x) (hi : x ≤ 20*scale m (i+1))
    (h : m*x + 2*slack m i ≤ center m i ∨ center m i + 2*slack m i ≤ x) :
    Safe m x := by
  intro j
  rcases lt_trichotomy j i with e|rfl|e
  · have := tick_far m e
    have := slack_scale m j
    have := scale_center m j
    exact .inr (by omega)
  · exact h
  · have : x ≤ 20*scale m j :=
      hi.trans (Nat.mul_le_mul_left _ (scale_mono m e))
    have hu := Nat.mul_le_mul_left m this
    have he : center m j = 5*(m*(20*scale m j)) + 100*scale m j := by
      unfold center
      ring
    have := slack_scale m j
    exact .inl (by omega)

/-- A sum of m safe terms misses the entire test interval. -/
theorem gap {ι : Type} {I : Finset ι} {f : ι → ℕ} (hm : 2 ≤ m) (k : #I = m)
    (a : ∀ l ∈ I, Safe m (f l))
    (lo : center m i ≤ (∑ l ∈ I, f l) + slack m i)
    (hi : (∑ l ∈ I, f l) ≤ center m i + slack m i) : False := by
  have sp := slack_pos m i
  have h (l) (hl : l ∈ I) : m*f l + 2*slack m i ≤ center m i := by
    have b : f l ≤ ∑ t ∈ I, f t := single_le_sum (fun _ _ => Nat.zero_le _) hl
    exact (a l hl i).resolve_right (by omega)
  have hh := sum_le_sum h
  rw [sum_add_distrib, ← mul_sum,sum_const,sum_const,k,smul_eq_mul,smul_eq_mul,
    ← Nat.left_distrib] at hh
  have pp := Nat.le_of_mul_le_mul_left hh (show 0 < m by omega)
  omega

def Blocked (m x : ℕ) : Prop :=
  ∃ a ≤ period m, ∃ f : Fin (m+1) → ℕ, (∀ l, Band m (f l)) ∧ ∑ l, f l = x+a

theorem band_location (a : Band m x) (hi : x ≤ 21*scale m (i+1)) :
    ∃ k : ℕ, k*(100*scale m i) ≤ x + 6*slack m i ∧
      x ≤ k*(100*scale m i) + 6*slack m i := by
  obtain ⟨j,l,u⟩ := a
  rcases lt_trichotomy j i with e|rfl|e
  · have := tick_far m e
    have := scale_center m j
    have := slack_scale m j
    have := tick_slack m i
    exact ⟨0, by simp, by rw [zero_mul]; omega⟩
  · exact ⟨1,by rwa [one_mul],by rwa [one_mul]⟩
  · have : scale m (i+1) ≤ scale m j := scale_mono m e
    have := slack_scale m j
    have := scale_pos m j
    omega

theorem blocked_location (b : Blocked m x) (hi : x ≤ 20*scale m (i+1)) :
    ∃ k : ℕ, k*(100*scale m i) ≤ x + 7*scale m i ∧
      x ≤ k*(100*scale m i) + 7*scale m i := by
  obtain ⟨a,ha,f,hf,he⟩ := b
  have le := (period_tick m i).trans ((tick_slack m i).trans (slack_scale m i))
  have u : scale m i ≤ scale m (i+1) := scale_mono m (Nat.le_succ i)
  have sm (l) : f l ≤ 21*scale m (i+1) := by
    have h : f l ≤ ∑ t, f t := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ l)
    omega
  choose k hk hu using fun l => band_location (i := i) (hf l) (sm l)
  refine ⟨∑ l, k l,?_⟩
  have h₁ := sum_le_sum (s := univ) fun l _ => hk l
  have h₂ := sum_le_sum (s := univ) fun l _ => hu l
  have e : (m+1) * (6 * slack m i) = 6 * scale m i := by unfold scale; ring
  rw [sum_add_distrib,← sum_mul,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,e,he] at h₁ h₂
  omega

end
end RichBasis.Powers
