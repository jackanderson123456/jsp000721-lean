import RichBasis.Threshold.Gap

/-!
# Forcing one prescribed term

Let y = a + (h-1)z. Keep the old prefix, keep z, and screen the
remaining summands. Any representation of y in the resulting set
uses a, even if short sums are padded by zeros.
-/

namespace RichBasis.Threshold

open Finset ComplexConjugate
noncomputable section

open scoped Classical

abbrev Mode (h : ℕ) := Option (Fin h × Fin h × Fin h × Fin (2*h+1))

structure Frame (h : ℕ) where
  hh : 2 ≤ h
  a : ℕ
  z : ℕ
  q : ℕ → ℕ
  mono : Monotone q
  pos : 0 < a
  old : a ≤ q 0
  far : h*q h < z

variable {h k p : ℕ} [NeZero p]

namespace Frame

variable (R : Frame h)

def y := R.a + (h-1)*R.z

def mixedTest (i s r : Fin h) (u : Fin (2*h+1)) : Test where
  scale := R.q i.val
  count := r.val+1
  target := (((R.y - s.val*R.z) / R.q i.val - u.val : ℕ) : ℤ)
  pos := R.pos.trans_le (R.old.trans (R.mono (Nat.zero_le _)))
  nonzero := Nat.succ_pos _

def guard : Mode h → Gate
  | none => ⟨0,direct h R.y (by have := R.hh; omega)⟩
  | some (i,s,r,u) => ⟨R.q (i.val+1),R.mixedTest i s r u⟩

def screen : Screen h (Mode h) where
  first := ⟨0,by have := R.hh; omega⟩
  y := R.y
  aux := R.guard

def retains (C : Arc h) (f : Job h k (Mode h) → ZMod p) (x : ℕ) : Prop :=
  x ≤ R.q 0 ∨ x = R.z ∨ R.y < x ∨ R.screen.allowed C f x

theorem gt : R.a < R.z := by
  have b := R.old.trans (R.mono (Nat.zero_le h))
  have hh := R.hh
  exact lt_of_le_of_lt (b.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < h))) R.far

theorem large_z : R.q 0 < R.z :=
  (R.mono (Nat.zero_le h)).trans_lt
    ((Nat.le_mul_of_pos_left _ (by have := R.hh; omega : 0 < h)).trans_lt R.far)

theorem lower_y : R.z ≤ R.y := by
  have hh := R.hh
  unfold y
  exact (Nat.le_mul_of_pos_left _ (by omega : 0 < h-1)).trans (Nat.le_add_left _ _)

theorem split_sum (x : Tuple h) (z : ℕ) :
    ∑ i, x i = (∑ i ∈ restSet x z, x i) + (h-(restSet x z).card)*z := by
  let s := restSet x z
  have e : ∑ i ∈ univ \ s, x i = ∑ _i ∈ univ \ s, z := by
    apply sum_congr rfl
    intro i hi
    by_contra n
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,n⟩)
  rw [← sum_add_sum_compl s,compl_eq_univ_sdiff,e,sum_const,smul_eq_mul,
    card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]

variable {R} {C : Arc h} {f : Job h k (Mode h) → ZMod p} {x : Tuple h}

theorem restricts (kept : ∀ i, R.retains C f (x i)) (total : ∑ i, x i = R.y)
    {Q : ℕ} (le : R.q 0 ≤ Q) {i : Fin h} (e : i ∈ highSet x R.z Q) :
    R.screen.allowed C f (x i) := by
  obtain ⟨hi,above⟩ := mem_filter.mp e
  have nz := (mem_filter.mp hi).2
  have b : x i ≤ R.y := total ▸ single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact (((kept i).resolve_left (not_le_of_gt (le.trans_lt above))).resolve_left nz).resolve_left
    (not_lt_of_ge b)

theorem proper_high (kept : ∀ i, R.retains C f (x i)) (total : ∑ i, x i = R.y)
    {Q : ℕ} (le : R.q 0 ≤ Q) : (highSet x R.z Q).card < h := by
  by_contra! big
  have e := eq_univ_of_card _ (show (highSet x R.z Q).card = Fintype.card (Fin h) by
    exact le_antisymm (card_le_univ _) (by simpa using big))
  have all : ∀ i, R.screen.allowed C f (x i) :=
    fun i => restricts kept total le (by rw [e]; exact mem_univ i)
  exact R.screen.reject_full (M := Mode h) none rfl all total

theorem mixed_sum {i s r : Fin h} {u : Fin (2*h+1)} {S : Finset (Fin h)}
    (sz : S.card = r.val+1)
    (sum : (R.y - s.val * R.z) / R.q i.val - u.val = ∑ j ∈ S, x j / R.q i.val) :
    (∑ j ∈ S, (R.mixedTest i s r u).atValue (x j)) = 0 := by
  simp only [mixedTest,Test.atValue,sum_sub_distrib,← mul_sum,sum_const,
    nsmul_eq_mul,sz,sum,Nat.cast_sum]
  exact sub_self _

theorem not_two (kept : ∀ i, R.retains C f (x i)) (total : ∑ i, x i = R.y)
    (many : 2 ≤ (restSet x R.z).card) : False := by
  let s : Fin h := ⟨h-(restSet x R.z).card,by have := R.hh; omega⟩
  have sh : s.val+1 ≤ h-1 := by
    change h-(restSet x R.z).card+1 ≤ _
    have := R.hh
    omega
  have e : R.y = (∑ j ∈ restSet x R.z, x j) + s.val * R.z :=
    total.symm.trans (split_sum x R.z)
  have margin : R.z ≤ ∑ j ∈ restSet x R.z, x j := by
    have b := Nat.mul_le_mul_right R.z sh
    rw [Nat.add_mul,one_mul] at b
    unfold y at e
    omega
  obtain ⟨i,stable,ns⟩ := size_gap R.q R.mono (R.far.trans_le margin)
  let S := highSet x R.z (R.q i.val)
  have sn : 1 ≤ S.card := card_pos.mpr ns
  have le := R.mono (Nat.zero_le i.val)
  have sh' : S.card < h := proper_high kept total le
  let r : Fin h := ⟨S.card-1,by omega⟩
  have qp := R.pos.trans_le (R.old.trans le)
  obtain ⟨u,hu⟩ := rounded x (restSet x R.z) S (filter_subset _ _) _ qp
    (fun j hj he => le_of_not_gt (fun b => he (mem_filter.mpr ⟨hj,b⟩)))
  have a : ∀ j ∈ S, R.screen.allowed C f (x j) :=
    fun _ hj => restricts kept total le hj
  let m : Mode h := some (i,s,r,u)
  have lb : ∀ j ∈ S, (R.screen.aux m).cutoff ≤ x j := by
    intro j hj
    change R.q (i.val+1) ≤ _
    change j ∈ highSet _ _ _ at hj
    rw [stable] at hj
    exact (mem_filter.mp hj).2.le
  apply Screen.reject_part m sn sh' a lb
  apply mixed_sum (i := i) (s := s) (r := r) (u := u)
  · change S.card = S.card-1+1
    omega
  · rwa [e,Nat.add_sub_cancel]

theorem forced (kept : ∀ i, R.retains C f (x i)) (total : ∑ i, x i = R.y) :
    (∃ i, x i = R.a) ∧ (∀ i, 0 < x i) := by
  have e := total.symm.trans (split_sum x R.z)
  have size : (restSet x R.z).card = 1 := by
    have sm : ¬ 2 ≤ (restSet x R.z).card := not_two kept total
    by_contra hn
    have he := card_eq_zero.mp (show (restSet x R.z).card = 0 by omega)
    rw [he,sum_empty,card_empty,Nat.sub_zero,zero_add] at e
    have dec : h*R.z = (h-1)*R.z + R.z := by
      have := R.hh
      rw [← Nat.succ_mul,show (h-1).succ = h by omega]
    rw [dec] at e
    unfold y at e
    have := R.gt
    omega
  obtain ⟨j,hj⟩ := card_eq_one.mp size
  rw [hj,card_singleton,sum_singleton] at e
  have ja := (Nat.add_right_cancel e).symm
  refine ⟨⟨j,ja⟩,fun i => ?_⟩
  by_cases iz : x i = R.z
  · rw [iz]
    exact R.pos.trans R.gt
  · have im : i ∈ restSet x R.z := mem_filter.mpr ⟨mem_univ _,iz⟩
    rw [hj,mem_singleton] at im
    rw [im,ja]
    exact R.pos

end Frame

end
end RichBasis.Threshold
