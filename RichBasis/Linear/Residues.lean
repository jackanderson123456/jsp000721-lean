import RichBasis.Linear.Core

/-!
# Small representatives of prescribed labels and colours
-/

namespace RichBasis.Linear

def seed (r b : ℕ) :=
  let a := (r+22)%29
  a + 29*((9*(b+13-a%13))%13)

theorem seed_data {r b : ℕ} (hr : r < 29) (hb : b < 13) :
    tag (seed r b) = r ∧ col (seed r b) = b ∧ seed r b < 377 := by
  have table : ∀ i ∈ List.range 29, ∀ j ∈ List.range 13,
      tag (seed i j) = i ∧ col (seed i j) = j ∧ seed i j < 377 := by decide +kernel
  exact table r (List.mem_range.mpr hr) b (List.mem_range.mpr hb)

theorem jump (x i : ℕ) : tag (x + 377*i) = tag x ∧ col (x + 377*i) = col x := by
  unfold tag col
  omega

theorem locate (lo : ℕ) {r b : ℕ} (hr : r < 29) (hb : b < 13) :
    ∃ x, lo ≤ x ∧ x ≤ lo+754 ∧ tag x = r ∧ col x = b := by
  obtain ⟨t,c,h⟩ := seed_data hr hb
  refine ⟨seed r b + 377*(lo/377+1),by omega,by omega,?_⟩
  rw [(jump _ _).1,(jump _ _).2]
  exact ⟨t,c⟩

theorem target (lo : ℕ) {r b : ℕ} (hr : r < 29) (hb : b < 13) :
    ∃ n, lo ≤ n ∧ tri n = r ∧ col n = b := by
  obtain ⟨n,h,_,t,c⟩ := locate lo (Nat.mod_lt (r+15) (by decide : 0 < 29)) hb
  exact ⟨n,h,by unfold tag at t; unfold tri; omega,c⟩

theorem double_target (lo : ℕ) {b : ℕ} (hb : b < 13) :
    ∃ n, lo ≤ n ∧ pair n = 0 ∧ col n = b := by
  obtain ⟨n,h,_,t,c⟩ := locate lo (by decide : 22 < 29) hb
  exact ⟨n,h,by unfold tag at t; unfold pair; omega,c⟩

theorem complement {a n r : ℕ} (ha : a ≤ n) (hr : r < 29)
    (he : tri n = (tag a+r)%29) : pair (n-a) = r := by
  rw [← Nat.add_sub_of_le ha,pair_add] at he
  exact (Nat.mod_eq_of_lt (pair_lt _)).symm.trans
    (Eq.trans (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) he) (Nat.mod_eq_of_lt hr))

theorem rest {a n r : ℕ} (ha : a ≤ n) (hr : r < 29)
    (he : pair n = (tag a+r)%29) : tag (n-a) = r := by
  rw [← Nat.add_sub_of_le ha,tag_add] at he
  exact (Nat.mod_eq_of_lt (tag_lt _)).symm.trans
    (Eq.trans (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) he) (Nat.mod_eq_of_lt hr))

theorem no_colour_match {a n : ℕ} (ha : a ≤ n) (h : col n ≠ col a) : col (n-a) ≠ 0 := by
  intro c
  apply h
  rw [← Nat.add_sub_of_le ha,col_add,c,add_zero,Nat.mod_eq_of_lt (col_lt a)]

end RichBasis.Linear
