import RichBasis.Block

/-!
# The target forces one old element

The argument applies to multisets of cardinality **at most** `k + 2`.
There is no distinctness assumption in this direction.
-/

namespace RichBasis.Block

open Multiset

variable {k : ℕ} {b : Block k} {A : Set ℕ}

private theorem sum_cap {T : Multiset ℕ} {N : ℕ} (h : ∀ x ∈ T, x ≤ N) :
    T.sum ≤ T.card * N := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons x T ih =>
    have hx := h x (mem_cons_self _ _)
    have ht := ih (fun a ha => h a (mem_cons_of_mem ha))
    rw [sum_cons, card_cons, Nat.succ_mul]
    omega

private theorem large_terms {T : Multiset ℕ} (h : ∀ x ∈ T,
    b.B ≤ x ∧ (b.M ∣ x ∨ (b.B + 32*b.D ≤ x ∧ x % b.M = b.M-1-b.s))) :
    T.card * b.B ≤ T.sum ∧
      (b.M ∣ T.sum ∨
      (T.card * b.B + 32*b.D ≤ T.sum ∧ T.sum % b.M = b.M-1-b.s) ∨
      T.card * b.B + 64*b.D ≤ T.sum) := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons x T ih =>
    obtain ⟨hx,hm⟩ := h x (mem_cons_self _ _)
    obtain ⟨ht,hd⟩ := ih (fun a ha => h a (mem_cons_of_mem ha))
    rw [sum_cons, card_cons, Nat.succ_mul]
    refine ⟨by omega, ?_⟩
    rcases hm with hm | ⟨he,hv⟩
    · rcases hd with hd | ⟨he,hv⟩ | hd
      · exact .inl (dvd_add hm hd)
      · right; left
        refine ⟨by omega, ?_⟩
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hm, zero_add, Nat.mod_mod, hv]
      · omega
    · rcases hd with hd | ⟨hu,_⟩ | hd
      · right; left
        refine ⟨by omega, ?_⟩
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, add_zero, Nat.mod_mod, hv]
      · omega
      · omega

private theorem Fits.locate (fit : b.Fits A) {x : ℕ}
    (hx : x ∈ A) (hxy : x ≤ b.Y) :
    (x ≤ b.L ∧ x % b.M ≠ b.M-1 ∧ (b.s ∈ A → x % b.M = b.s → x = b.s)) ∨
    (b.B ≤ x ∧ x ≤ b.H ∧
      (b.M ∣ x ∨ (b.B + 32*b.D ≤ x ∧ x % b.M = b.M-1-b.s))) := by
  by_cases hp : b.P < x
  · rcases (fit.inside hp hxy).mp hx with h | h | h
    · exact .inl ⟨h.1, h.2.1, fun hs he => (h.2.2 he hs).elim⟩
    · have := b.hh; have := b.jd
      exact .inr ⟨h.1, by omega, .inl h.2.2⟩
    · obtain ⟨hu,hv,hm⟩ := h
      exact .inr ⟨by omega, hv, hm.imp_right (fun e => ⟨hu,e⟩)⟩
  · have := b.pL; have := b.pm
    left
    rw [Nat.mod_eq_of_lt (by omega : x < b.M)]
    omega

private theorem high_count {a c : ℕ} (b : Block k)
    (hc : a + c ≤ k + 2) (hs : b.Y ≤ a * b.H + c * b.L)
    (hs' : a * b.B ≤ b.Y) : a = k+1 := by
  have hp := b.dpos
  have hmd := b.md
  have hmpos := b.mpos
  have hl := b.dl
  have hb := b.lb
  by_cases ha : a ≤ k
  · have hmul := Nat.mul_le_mul_right b.L hc
    have hLH : b.L ≤ b.H := by have := b.hh; omega
    have ht := Nat.mul_le_mul_right (b.H - b.L) ha
    have hu : a*b.H + k*b.L ≤ k*b.H + a*b.L := by
      rw [Nat.mul_sub, Nat.mul_sub] at ht
      have := Nat.mul_le_mul_left a hLH
      have := Nat.mul_le_mul_left k hLH
      omega
    have := b.ylow
    rw [Nat.add_mul, Nat.add_mul] at hmul
    omega
  · by_contra he
    have ht := Nat.mul_le_mul_right b.B (show k+2 ≤ a by omega)
    have hy := b.yhigh
    rw [Nat.add_mul] at ht hy
    omega

private theorem residue_needed {u v : ℕ} (b : Block k)
    (he : u + v = b.Y)
    (hm : b.M ∣ u ∨ u % b.M = b.M-1-b.s)
    (hv : v % b.M ≠ b.M-1) : v % b.M = b.s := by
  have hy := b.ymod
  rw [← he, Nat.add_mod] at hy
  rcases hm with hm|hm
  · rw [Nat.mod_eq_zero_of_dvd hm, zero_add, Nat.mod_mod] at hy
    contradiction
  · rw [hm] at hy
    have hsm := b.sm
    have ht := Nat.mod_lt v b.mpos
    by_cases h : b.M-1-b.s + v % b.M < b.M
    · rw [Nat.mod_eq_of_lt h] at hy
      omega
    · rw [Nat.mod_eq_sub_mod (le_of_not_gt h),
          Nat.mod_eq_of_lt (by omega : b.M-1-b.s + v % b.M - b.M < b.M)] at hy
      omega

/-- Any representation of the target from the set must use the tested
old element, whenever that element belongs to the set. -/
theorem Fits.forces (fit : b.Fits A) (hs : b.s ∈ A) (T : Multiset ℕ)
    (hA : ∀ x ∈ T, x ∈ A) (hc : T.card ≤ k+2) (hn : T.sum = b.Y) : b.s ∈ T ∧ T.card = k + 2 := by
  let U := T.filter (fun x => b.B ≤ x)
  let V := T.filter (fun x => ¬b.B ≤ x)
  have hUV : U + V = T := filter_add_not _ _
  have hU (x) (hx : x ∈ U) := by
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    have h := fit.locate (hA x ha) ((le_sum_of_mem ha).trans hn.le)
    exact h.resolve_left (fun hl => by
      have := b.lb; have := b.dl; have := b.dpos; omega)
  have hV (x) (hx : x ∈ V) := by
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    have h := fit.locate (hA x ha) ((le_sum_of_mem ha).trans hn.le)
    exact h.resolve_right (fun hg => hb hg.1)
  obtain ⟨hl,hr⟩ := large_terms (b := b) (T := U)
    (fun x hx => ⟨(hU x hx).1,(hU x hx).2.2⟩)
  have hu := sum_cap (T := U) (N := b.H) (fun x hx => (hU x hx).2.1)
  have hv := sum_cap (T := V) (N := b.L) (fun x hx => (hV x hx).1)
  have hcard : U.card + V.card ≤ k+2 := by rw [← card_add, hUV]; exact hc
  have he : U.sum + V.sum = b.Y := by rw [← sum_add, hUV, hn]
  have hcnt := high_count (a := U.card) (c := V.card) b hcard (by omega) (by omega)
  have hm : b.M ∣ U.sum ∨ U.sum % b.M = b.M-1-b.s := by
    have := b.yhigh
    rw [hcnt] at hr
    rcases hr with h|h|h
    · exact .inl h
    · exact .inr h.2
    · omega
  rcases (show V.card = 0 ∨ V.card = 1 by omega) with hz|ho
  · have hz' := card_eq_zero.mp hz
    rw [hz', sum_zero] at he
    have ht := residue_needed b he hm (by rw [Nat.zero_mod]; have := b.pm; omega)
    rw [Nat.zero_mod] at ht
    have := b.hs
    omega
  · obtain ⟨v,hv'⟩ := card_eq_one.mp ho
    have hmem : v ∈ V := by rw [hv']; simp
    rw [hv', sum_singleton] at he
    have hlow := hV v hmem
    have heq := hlow.2.2 hs (residue_needed b he hm hlow.2.1)
    constructor
    · rw [← heq]
      exact (mem_filter.mp hmem).1
    · have hm' : U.card + V.card = T.card := by rw [← card_add, hUV]
      have : V.card = 1 := by rw [hv', card_singleton]
      omega

end RichBasis.Block
