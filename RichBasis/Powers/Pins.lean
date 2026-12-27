import RichBasis.Powers.Representation

/-!
# Each sufficiently late pin belongs to every subbasis

The test target has the pin as its only possible special
summand, including when short sums are padded with zero.
-/

namespace RichBasis.Powers

open Finset
noncomputable section
variable {m : ℕ}
open Filter
variable {D : Prop} {B : Set ℕ} {n i j : ℕ}

theorem forced (hm : 2 ≤ m) (hb : Inside B m)
    {f : Fin (m+1) → ℕ} (hf : Gives D B univ f (test m j)) :
    ∃ l, f l = pin m j ∧ ∀ r, r ≠ l → Safe m (f r) ∧
      ∃ a : Fin m, Arm a (tag m (f r)) := by
  obtain ⟨w,hw,t⟩ := hf.fits hb
  have he := hf.read m
  have k : #(univ : Finset (Fin (m+1))) = m+1 := by simp
  rw [k,test_stamp] at he
  obtain ⟨l,hl,hw'⟩ := require_pin t k he
  have el := hw l hl
  rw [hw'] at el
  obtain ⟨i,ei⟩ := pin_value el
  have hle : pin m i ≤ test m j := by
    rw [← ei,← hf.2.1]
    exact single_le_sum (fun _ _ => Nat.zero_le _) hl
  have r := hf.remove l hl
  rw [ei] at r
  have k' : #(univ.erase l) = m := by rw [card_erase_of_mem hl,k]; omega
  have hr : stamp m m (test m j - pin m i) = red m := by
    rw [stamp_sub m m hle,test_stamp,pin_tag,add_sub_cancel_right]
  have a := r.only_arms hm hb k' hr
  have hij : i = j := by
    have := tick_slack m j
    have := slack_scale m j
    have := test_bounds m j
    have := period_tick m j
    have := scale_center m j
    have := scale_pos m j
    rcases lt_trichotomy i j with h|h|h
    · have := pin_before m h
      exact (gap (i := j) hm k' a (by rw [r.2.1]; omega) (by rw [r.2.1]; omega)).elim
    · exact h
    · have := scale_far m h
      have := (pin_bounds m i).1
      omega
  refine ⟨l,ei.trans (congrArg _ hij),fun r' hr' => ?_⟩
  have u := r.read m
  rw [k',hr] at u
  have th : Fits (univ.erase l) w (fun i => tag m (f i)) :=
    fun i hi => t i (mem_of_mem_erase hi)
  have hh := mem_erase.mpr ⟨hr',mem_univ r'⟩
  obtain ⟨b,e,_⟩ := full_arms th (red_full hm th k' u) k' r' hh
  have hh' := th _ hh
  rw [e] at hh'
  exact ⟨a _ hh,b,hh'⟩

theorem pin_of_test (hm : 2 ≤ m) (hb : Inside B m) (h : Has D B (m+1) (test m j)) :
    pin m j ∈ B := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨l,e,_⟩ := forced hm hb hf
  rw [← e]
  exact hf.1 _ (mem_univ _)

theorem pins_late (hm : 2 ≤ m) (hb : Inside B m) (h : Works D B (m+1)) :
    ∀ᶠ j : ℕ in atTop, pin m j ∈ B := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  exact (eventually_ge_atTop N).mono fun j hj =>
    pin_of_test hm hb (hN _ (hj.trans (test_large m j).le))

theorem no_zero_test (hm : 2 ≤ m) (hb : Inside B m) {f : Fin (m+1) → ℕ}
    (hf : Gives D B univ f (test m j)) : ∀ l, f l ≠ 0 := by
  obtain ⟨i,e,r⟩ := forced hm hb hf
  intro l eq
  by_cases h : l = i
  · subst l
    have := pin_large m j
    omega
  · obtain ⟨a,ha⟩ := (r l h).2
    rw [eq,tag_zero] at ha
    exact arm_not_special hm ha (.inl (padKey m)) rfl

/-- When subtracting the old pin leaves a blocked remainder, the
pin on the current scale is available and escapes the blocked set. -/
theorem escape {p : ℕ} (w : Window m i n) (small : p ≤ scale m i)
    (h : Blocked m (n-p)) :
    10*scale m i ≤ n - pin m i ∧ ¬ Blocked m (n - pin m i) := by
  obtain ⟨lo,hi⟩ := w
  obtain ⟨k,ha,hb⟩ := blocked_location (i := i) h (by omega)
  have sp := scale_pos m i
  have pp := pin_bounds m i
  have hk : 1 ≤ k := by
    by_contra! he
    rw [show k = 0 by omega,zero_mul] at hb
    omega
  have big := Nat.mul_le_mul_right (100*scale m i) hk
  rw [one_mul] at big
  refine ⟨by omega,fun t => ?_⟩
  obtain ⟨l,hc,hd⟩ := blocked_location (i := i) t (by omega)
  rcases lt_or_ge l k with hl|hl
  · have sm : (l+1)*(100*scale m i) ≤ k*(100*scale m i) :=
      Nat.mul_le_mul_right _ hl
    rw [Nat.add_mul,one_mul] at sm
    omega
  · have := Nat.mul_le_mul_right (100*scale m i) hl
    omega

end
end RichBasis.Powers
