import RichBasis.Rising.Support
import RichBasis.Rising.LongWait
import RichBasis.Rising.Rate

/-!
# Matching upper bounds for infinitely many targets
-/

namespace RichBasis.Rising

open Finset Filter Powers
open Wide hiding World Layout Plan Block
open Wide.Size
open scoped Classical
noncomputable section
variable {m : ℕ}

open Design

namespace Site
variable (w : Site m)
variable {i j k v : ℕ}

open Real

theorem v_exp (i : ℕ) : 4^i ≤ w.s.V i := by
  induction i with
  | zero => exact w.s.vpos _
  | succ k ih =>
    have := w.s.earlier (show k < k+1 by omega)
    have := w.s.vu k
    have := w.s.un k
    rw [pow_succ]; omega

theorem log_four : 1 ≤ log 4 := by
  have g := log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
  rw [log_inv] at g
  rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
  norm_num at *
  linarith

theorem target_log (i : ℕ) : (i:ℝ) ≤ log (w.world.target i) := by
  have b : (4:ℝ)^i ≤ w.world.target i := by
    have := w.v_exp i
    have := w.s.vu i
    have := w.s.un i
    have l : w.s.N i < w.world.target i := (w.world.target_spec i).1
    exact_mod_cast (show 4^i ≤ w.world.target i by omega)
  apply le_trans _ (log_le_log (by positivity) b)
  rw [log_pow]
  exact le_mul_of_one_le_right (by positivity) log_four

theorem pin_factor (p : 0 < j) (b : j^j ≤ i)
    (z : 1 ≤ log (log (log (w.world.target i:ℝ)))) :
    (j:ℝ)+1 ≤ 4*(log (log (w.world.target i:ℝ)) / log (log (log (w.world.target i:ℝ)))) := by
  let Z := log (log (w.world.target i:ℝ))
  have q : 1 ≤ (j:ℝ) := by exact_mod_cast p
  have jp : 0 < (j:ℝ) := by linarith
  have a : (j:ℝ)*log j ≤ Z := by
    have l : (j:ℝ)^j ≤ log (w.world.target i:ℝ) :=
      (show (j:ℝ)^j ≤ (i:ℝ) by exact_mod_cast b).trans (w.target_log i)
    rw [← log_pow]
    exact log_le_log (by positivity) l
  have zp : 0 < Z := by
    have l : 0 ≤ Z := (mul_nonneg jp.le (log_nonneg q)).trans a
    refine lt_of_le_of_ne l ?_
    intro e
    change 1 ≤ log Z at z
    rw [← e,log_zero] at z
    norm_num at z
  have f := log_le_self (div_pos zp jp).le
  rw [log_div zp.ne' jp.ne',le_div_iff₀ jp] at f
  have h : 0 < log Z := by change 1 ≤ log Z at z; linarith
  change (j:ℝ)+1 ≤ 4*(Z/log Z)
  rw [← mul_div_assoc,le_div_iff₀ h]
  nlinarith [mul_le_mul_of_nonneg_right q h.le]

theorem matching (N : ℕ) :
    ∃ n ≥ N, ∃ U : Finset ℕ,
      ((#U:ℕ):ℝ) ≤ 4*(log (log n)/log (log (log n))) ∧
      (∀ T ∈ allReps w.world.A (m+1) n, T.card = m+1 ∧ ∃ x ∈ U, x ∈ T) ∧
      (allReps w.world.A (m+1) n).card ≤ #U*n^(m-1) := by
  obtain ⟨L,h⟩ := eventually_atTop.mp logs_large
  let j := L+N+1
  have p : 0 < j := by unfold j; omega
  obtain ⟨i,b,F,e⟩ := w.P.late_pin p
  have f : j ≤ w.world.target i := by
    have y : j ≤ j^j := by simpa using Nat.pow_le_pow_right p (show 1 ≤ j from p)
    exact y.trans (b.trans (w.world.target_large i).le)
  unfold j at f
  let a : w.P.Task := (.inr (.inl j),F)
  have k : #(w.chosenSet a) = j+1 := w.card_chosen (w.P.run_info e).1
  refine ⟨w.world.target i,by omega,w.chosenSet a,?_,fun _ => w.transversal e,?_⟩
  · rw [k,Nat.cast_add,Nat.cast_one]
    exact w.pin_factor p b (h _ (by omega)).2
  · rw [k]
    exact w.target_upper e

end Site

end
end RichBasis.Rising
