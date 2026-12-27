import RichBasis.Strict.Word

/-!
# Forcing a representation with all entries distinct, even against repetitions
-/

namespace RichBasis.Strict

open Finset Threshold
noncomputable section
open scoped Classical


variable {h k p : ℕ} [NeZero p]

namespace Rig

variable (R : Rig h)

def mixedTest (i : Fin h) (s : Word h) (r : Fin h) (u : Fin (2*h+1)) : Test where
  scale := R.q i.val
  count := r.val+1
  target := (((R.y - R.totalWord s) / R.q i.val - u.val : ℕ) : ℤ)
  pos := R.pos.trans_le (R.old.trans (R.mono (Nat.zero_le _)))
  nonzero := Nat.succ_pos _

def guard : TestMode h → Gate
  | none => ⟨0,direct h R.y (by have := R.hh; omega)⟩
  | some (i,s,r,u) => ⟨R.q (i.val+1),R.mixedTest i s r u⟩

def screen : Screen h (TestMode h) where
  first := ⟨0,by have := R.hh; omega⟩
  y := R.y
  aux := R.guard

def retains (C : Arc h) (f : Job h k (TestMode h) → ZMod p) (x : ℕ) : Prop :=
  x ≤ R.q 0 ∨ x ∈ R.Z ∨ R.y < x ∨ R.screen.allowed C f x

variable {R} {C : Arc h} {f : Job h k (TestMode h) → ZMod p} {x : Tuple h}

theorem restricts (kept : ∀ i, R.retains C f (x i)) (total : ∑ i, x i = R.y)
    {Q : ℕ} (le : R.q 0 ≤ Q) {i : Fin h} (e : i ∈ R.high x Q) :
    R.screen.allowed C f (x i) := by
  obtain ⟨hi,above⟩ := mem_filter.mp e
  have nz := (mem_filter.mp hi).2
  have b : x i ≤ R.y := total ▸ single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact (((kept i).resolve_left (not_le_of_gt (le.trans_lt above))).resolve_left nz).resolve_left
    (not_lt_of_ge b)

theorem proper_high (kept : ∀ i, R.retains C f (x i)) (total : ∑ i, x i = R.y)
    {Q : ℕ} (le : R.q 0 ≤ Q) : (R.high x Q).card < h := by
  by_contra! big
  have e := eq_univ_of_card _ (show (R.high x Q).card = Fintype.card (Fin h) by
    exact le_antisymm (card_le_univ _) (by simpa using big))
  have all : ∀ i, R.screen.allowed C f (x i) :=
    fun i => restricts kept total le (by rw [e]; exact mem_univ i)
  exact R.screen.reject_full (M := TestMode h) none rfl all total

theorem mixed_sum {i r : Fin h} {s : Word h} {u : Fin (2*h+1)} {S : Finset (Fin h)}
    (sz : S.card = r.val+1)
    (sum : (R.y - R.totalWord s) / R.q i.val - u.val = ∑ j ∈ S, x j / R.q i.val) :
    (∑ j ∈ S, (R.mixedTest i s r u).atValue (x j)) = 0 := by
  simp only [mixedTest,Test.atValue,sum_sub_distrib,← mul_sum,sum_const,
    nsmul_eq_mul,sz,sum,Nat.cast_sum]
  exact sub_self _

theorem no_margin (kept : ∀ i, R.retains C f (x i)) (total : ∑ i, x i = R.y)
    (large : h*R.q h < ∑ j ∈ R.other x, x j) : False := by
  let s := R.letters x
  have e : R.y = (∑ j ∈ R.other x, x j) + R.totalWord s := by
    rw [show R.totalWord s = _ from R.decode x]
    exact total.symm.trans (R.split_sum x)
  obtain ⟨i,stable,ns⟩ := R.gap R.q R.mono large
  let S := R.high x (R.q i.val)
  have sn : 1 ≤ S.card := card_pos.mpr ns
  have le := R.mono (Nat.zero_le i.val)
  have sh' : S.card < h := proper_high kept total le
  let r : Fin h := ⟨S.card-1,by omega⟩
  have qp := R.pos.trans_le (R.old.trans le)
  obtain ⟨u,hu⟩ := rounded x (R.other x) S (filter_subset _ _) _ qp
    (fun j hj he => le_of_not_gt (fun b => he (mem_filter.mpr ⟨hj,b⟩)))
  have a : ∀ j ∈ S, R.screen.allowed C f (x j) :=
    fun _ hj => restricts kept total le hj
  let m : TestMode h := some (i,s,r,u)
  have lb : ∀ j ∈ S, (R.screen.aux m).cutoff ≤ x j := by
    intro j hj
    change R.q (i.val+1) ≤ _
    change j ∈ R.high _ _ at hj
    rw [stable] at hj
    exact (mem_filter.mp hj).2.le
  apply Screen.reject_part m sn sh' a lb
  apply mixed_sum (i := i) (s := s) (r := r) (u := u)
  · change S.card = S.card-1+1
    omega
  · rwa [e,Nat.add_sub_cancel]


theorem forced (kept : ∀ i, R.retains C f (x i)) (total : ∑ i, x i = R.y) :
    bag x = R.a ::ₘ R.Z.val := by
  have e := total.symm.trans (R.split_sum x)
  have r : R.reserved x = R.Z.val := by
    have q := R.bound_a
    unfold y at e
    have l : (R.reserved x).card ≤ h := by rw [R.reserved_size]; omega
    rcases R.sep (R.reserved x) l (R.reserved_mem x) (by omega) with f|f
    · exact f
    · exact (no_margin kept total (by omega)).elim
  have sz := R.reserved_size x
  rw [r,← Finset.card_def,R.count] at sz
  have hh := R.hh
  obtain ⟨j,hj⟩ := card_eq_one.mp (show #(R.other x) = 1 by omega)
  rw [hj,sum_singleton,r,y] at e
  have ja := Nat.add_right_cancel e
  have z : (univ : Finset (Fin h)).val = j ::ₘ (univ \ R.other x).val := by
    rw [hj,sdiff_singleton_eq_erase]
    exact (Multiset.cons_erase (show j ∈ (univ : Finset (Fin h)).val from mem_univ j)).symm
  rw [bag,z,Multiset.map_cons,← ja,← r]
  rfl

end Rig

end
end RichBasis.Strict
