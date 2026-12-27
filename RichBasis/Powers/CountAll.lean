import RichBasis.Powers.CountArms

/-!
# Uniform lower count in every window

Inside the exceptional interval use the current pin, or use the
packet of the ordinary anchor. Outside it use a fixed small term
and the arm progressions.
-/

namespace RichBasis.Powers

open Finset
noncomputable section
variable {m : ℕ}
open Filter
variable {n i a : ℕ}

theorem via_packet (hm : 2 ≤ m) {u : Key m} (hu : u ≠ pinKey m)
    (e : stamp m (m+1) n = red m + post u)
    (lo : center m i ≤ n + 5*slack m i)
    (hi : n ≤ center m i + 5*slack m i) : Count m n i := by
  let q := 100*scale m i
  let l := Fin.last m
  let a := point (strip (u,l)) q 0
  let r := fun j : Fin m => strip (u,j.castSucc)
  have e₁ : q < a ∧ a ≤ q + period m := point_first _ _
  have sp := scale_pos m i
  have b := scale_center m i
  have su := slack_scale m i
  have t := tick_slack m i
  have mt := period_tick m i
  have h₀ : 200*scale m i ≤ center m i := by
    have := Nat.mul_le_mul_right (scale m i) (show 2 ≤ m+1 by omega)
    unfold center
    omega
  have aq : 100*scale m i < a := e₁.1
  have au : a ≤ 100*scale m i + tick m i := e₁.2.trans (Nat.add_le_add_left mt _)
  have le : a ≤ n := by omega
  have tagA : tag m a = strip (u,l) := point_tag _ _ _
  have ma : a ∈ A m :=
    band_mem hu (by omega) tagA ⟨i,by omega,by omega⟩
  have inj : Function.Injective r := by
    intro j k eq
    have h : (u,j.castSucc) = (u,k.castSucc) := strip_inj hm eq
    exact Fin.ext (congrArg (fun x : Bit m => x.2.val) h)
  have ne (j : Fin m) : r j ≠ tag m a := by
    rw [tagA]
    intro h
    have hh : (u,j.castSucc) = (u,Fin.last m) := strip_inj hm h
    have t : j.val = m := congrArg (fun x : Bit m => x.2.val) hh
    omega
  have total : ∑ j, r j = stamp m m (n-a) := by
    rw [stamp_sub m m le,e,tagA,← packet_sum hm,Fin.sum_univ_castSucc]
    exact (add_sub_cancel_right _ _).symm
  have h : Count m (n-a+a) i := by
    apply choices (b := 100*scale m i) hm r ⟨0,by omega⟩ ma inj ne total
    · intro j _ x h w tx
      exact band_mem hu (by omega) (l := j.castSucc) tx ⟨i,by omega,by omega⟩
    · intro y h w
      obtain ⟨le,hp,band⟩ := packet_box hm lo hi aq au h w
      exact ⟨le,fun e => band_mem hu hp (l := (⟨0,by omega⟩ : Fin m).castSucc) e band⟩
  rwa [Nat.sub_add_cancel le] at h

theorem via_current (hm : 2 ≤ m) (w : Window m i n)
    (e : stamp m (m+1) n = red m + post (pinKey m))
    (lo : center m i ≤ n + 5*slack m i)
    (hi : n ≤ center m i + 5*slack m i) : Count m n i := by
  have b := scale_center m i
  have h : 200*scale m i ≤ center m i := by
    have := Nat.mul_le_mul_right (scale m i) (show 2 ≤ m+1 by omega)
    unfold center
    omega
  have su := slack_scale m i
  have pp := pin_bounds m i
  have le : pin m i ≤ n := by omega
  have c : Core (stamp m m (n - pin m i)) := by
    rw [stamp_sub _ _ le,e,pin_tag,add_sub_cancel_right]
    exact core_red m
  have t := via_low (i := i) (s := .inl (pinKey m)) hm (pin_mem m i) (pin_tag m i) c
    (by omega) ((Nat.sub_le _ _).trans w.2) (by omega)
  rwa [Nat.sub_add_cancel le] at t

theorem local_count (hm : 2 ≤ m) (ip : 1 ≤ i) (w : Window m i n) : Count m n i := by
  obtain ⟨u,hu⟩ := choose_key (stamp m (m+1) n)
  have small : ∃ a ∈ A m, a ≤ tick m i ∧ tag m a = post u := by
    by_cases he : u = pinKey m
    · subst u
      exact ⟨_,pin_mem m 0,pin_before m ip,pin_tag _ _⟩
    · exact ⟨_,anchor_mem he,(anchor_spec _).2.1.trans (period_tick m i),(anchor_spec _).2.2⟩
  obtain ⟨a,ha,sa,ta⟩ := small
  have l := w.1
  have hi := w.2
  have s := slack_scale m i
  have t := tick_slack m i
  have le : a ≤ n := by omega
  have c : Core (stamp m m (n-a)) := by
    rw [stamp_sub _ _ le,ta]
    exact hu (.inl u) rfl
  by_cases good : stamp m m (n-a) ≠ red m ∨ n-a + 4*slack m i ≤ center m i ∨
      center m i + 4*slack m i ≤ n-a
  · have q := via_arms hm ha (s := .inl u) ta c (by omega) (by omega) good
    rwa [Nat.sub_add_cancel le] at q
  push Not at good
  obtain ⟨eq,lo,up⟩ := good
  rw [stamp_sub m m le,ta,sub_eq_iff_eq_add] at eq
  by_cases h : u = pinKey m
  · subst u
    exact via_current hm w eq (by omega) (by omega)
  · exact via_packet hm h eq (by omega) (by omega)

theorem distinct (hm : 2 ≤ m) : Distinct (A m) (m+1) := by
  apply (windows m 1).mono
  rintro n ⟨i,ip,w⟩
  exact card_pos.mp (lt_of_lt_of_le (pow_pos (quota_pos m i) _) (local_count hm ip w))

theorem rich (hm : 2 ≤ m) :
    ∀ᶠ n : ℕ in atTop, n^(m-1) ≤ price m^(m-1) * (reps (A m) (m+1) n).card := by
  apply (windows m 1).mono
  rintro n ⟨i,ip,w⟩
  have h := Nat.pow_le_pow_left (price_bound w) (m-1)
  rw [mul_pow] at h
  exact h.trans (Nat.mul_le_mul_left _ (local_count hm ip w))

end
end RichBasis.Powers
