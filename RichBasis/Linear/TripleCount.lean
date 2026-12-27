import RichBasis.Linear.PairCount
import RichBasis.Linear.Tables

/-!
# Linear lower bound for every sufficiently large target

The two exceptional congruences of a missing pair are handled together:
the colours on rows 1,12,13 permit exactly the required triples for
the three special labels.
-/

namespace RichBasis.Linear

set_option maxRecDepth 5000

variable {n j : ℕ}

theorem complete_third {a x y w b : ℕ} (hw : w < 29) (hb : b < 13)
    (e : a+x+y = n) (t : tri n = (tag a + tag x + w)%29)
    (v : col n = (col a + col x + b)%13) : tag y = w ∧ col y = b := by
  rw [← e,tri_add] at t
  rw [← e,col_three] at v
  have tr := tag_lt y
  have vr := col_lt y
  constructor
  · have h : tag y % 29 = w % 29 := Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) t
    rwa [Nat.mod_eq_of_lt tr,Nat.mod_eq_of_lt hw] at h
  · have h : col y % 13 = b % 13 := Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) v
    rwa [Nat.mod_eq_of_lt vr,Nat.mod_eq_of_lt hb] at h

theorem mid_case (t : tri n ∈ special) (v : col n = colour (tri n))
    (lo : 2940 * scale j ≤ n) (hi : n ≤ 3061 * scale j) : Rich j n := by
  have table : ∀ i ∈ special, ∃ u ∈ wings, ∃ w ∈ wings,
      i = (u+w+w)%29 ∧ colour i = (colour u+colour w+colour w)%13 := by decide
  have data : ∀ i ∈ wings, i < 29 ∧ colour i < 13 := by decide
  obtain ⟨u,hu,w,hw,rt,rv⟩ := table _ t
  obtain ⟨a,la,ua,ta,ca⟩ := locate (1000 * scale j) (data _ hu).1 (data _ hu).2
  have sp := scale_min j
  have ba := wing_mem hu ta ca (fun _ => ⟨j,.inl ⟨by omega,by omega⟩⟩)
  have small : a ≤ n := by omega
  suffices Rich j (a+(n-a)) by rwa [Nat.add_sub_of_le small] at this
  apply strip (lo := (n-a)/2) (hi := (n-a)/2+scale j) ba
    (data _ hw).1 (data _ hw).2 (by omega)
  intro x lx ux tx cx
  have e : a+x+(n-a-x) = n := by omega
  obtain ⟨ty,cy⟩ := complete_third (data _ hw).1 (data _ hw).2 e
    (by rw [ta,tx]; exact rt) (by rw [ca,cx,v]; exact rv)
  exact ⟨wing_mem hw tx cx (fun _ => ⟨j,.inl ⟨by omega,by omega⟩⟩),by omega,
    wing_mem hw ty cy (fun _ => ⟨j,.inl ⟨by omega,by omega⟩⟩)⟩

theorem rich_zero {a : ℕ} (ba : a ∈ A) (t : tri n = tag a) (s : a ≤ n)
    (lo : 300 * scale j ≤ n-a) (hi : n-a ≤ 4000000 * scale j)
    (ok : n-a ≤ 2940 * scale j ∨ 3060 * scale j ≤ n-a ∨ col (n-a) ≠ 0) :
    Rich j n := by
  have hr := complement s (by decide : 0 < 29)
    (by rw [t,add_zero,Nat.mod_eq_of_lt (tag_lt _)])
  simpa only [Nat.add_sub_of_le s] using rich_dense ba hr lo hi ok

theorem rich_all (lo : 400 * scale (j+1) ≤ n) (hi : n ≤ 4000000 * scale (j+1)) :
    Rich (j+1) n := by
  have sp := scale_min (j+1)
  have jump0 : 10000 * scale 0 ≤ scale (j+1) := scale_gap (Nat.zero_lt_succ j)
  rcases routing _ (List.mem_range.mpr (tri_lt n)) with t|t|t|⟨w,hw,r,hr,rt⟩
  · obtain ⟨a,ha,ba,ta,ca⟩ := small_stock _ (col_lt n)
    exact rich_zero ba (t.trans ta.symm) (by omega) (by omega) (by omega)
      (.inr (.inr (no_colour_match (by omega) (Ne.symm ca))))
  · by_cases h : n ≤ 2940 * scale (j+1) ∨ 3061 * scale (j+1) ≤ n
    · have b : pin 0 ≤ scale (j+1) := by unfold pin; omega
      exact rich_zero (pin_mem 0) (t.trans (pin_data 0).1.symm)
        (by omega) (by omega) (by omega) (by omega)
    · have b : pin (j+1) = 450 * scale (j+1)+114 := rfl
      exact rich_zero (pin_mem (j+1)) (t.trans (pin_data _).1.symm)
        (by omega) (by omega) (by omega) (.inl (by omega))
  · have ht : ∀ i ∈ special, i ∈ controls := by decide
    obtain ⟨ta,ca,_,ua⟩ := tag_anchor (ht _ t)
    by_cases h : n - anchor (tri n) ≤ 2940 * scale (j+1) ∨
        3060 * scale (j+1) ≤ n - anchor (tri n)
    · exact rich_zero (anchor_mem (ht _ t)) ta.symm (by omega) (by omega) (by omega)
        (h.imp_right Or.inl)
    · by_cases eq : col n = colour (tri n)
      · exact mid_case t eq (by omega) (by omega)
      · exact rich_zero (anchor_mem (ht _ t)) ta.symm (by omega) (by omega) (by omega)
          (.inr (.inr (no_colour_match (by omega) (by rwa [ca]))))
  · obtain ⟨a,ua,ba,ta⟩ := small_terms r hr
    have tr := tri_lt n
    have s : a ≤ n := by omega
    have pr : pair (n-a) = w := complement s (by omega)
      (by rw [ta,add_comm r,rt,Nat.mod_eq_of_lt tr])
    have h := rich_wing (j := j) ba pr hw (by omega) (by omega)
    rwa [Nat.add_sub_of_le s] at h

/-- The count is of sets, with three different summands. -/
theorem linear_bound (hn : 400 * scale 1 ≤ n) :
    n ≤ 1600000000000 * (reps A 3 n).card := by
  obtain ⟨j,lo,hi⟩ := tiled n hn
  have h := rich_all lo hi
  unfold Rich at h
  omega

end RichBasis.Linear
