import RichBasis.Strict.Separated
import RichBasis.Threshold.Gap

/-!
# Encoding all uses of the special summands by a finite word
-/

namespace RichBasis.Strict

open Finset Threshold
noncomputable section
open scoped Classical


abbrev Word (h : ℕ) := Fin h → Option (Fin (h-1))
abbrev TestMode (h : ℕ) := Option (Fin h × Word h × Fin h × Fin (2*h+1))

structure Rig (h : ℕ) where
  hh : 2 ≤ h
  a : ℕ
  Z : Finset ℕ
  q : ℕ → ℕ
  mono : Monotone q
  pos : 0 < a
  old : a ≤ q 0
  count : #Z = h-1
  far : ∀ z ∈ Z, h*q h < z
  sep : Separated h (h*q h) Z

variable {h k p : ℕ} [NeZero p]

namespace Rig
variable (R : Rig h)

def y := R.a + R.Z.val.sum

theorem bound_a : R.a ≤ h*R.q h :=
  (R.old.trans (R.mono (Nat.zero_le h))).trans
    (Nat.le_mul_of_pos_left _ (by have := R.hh; omega))

theorem large {z} (hz : z ∈ R.Z) : R.q 0 < z :=
  (R.mono (Nat.zero_le h)).trans_lt
    ((Nat.le_mul_of_pos_left _ (by have := R.hh; omega : 0 < h)).trans_lt (R.far z hz))

theorem out : R.a ∉ R.Z := fun t => (R.large t).not_ge R.old

theorem lower_y : R.q 0 < R.y := by
  obtain ⟨z,b⟩ := card_pos.mp (show 0 < #R.Z by rw [R.count]; have := R.hh; omega)
  have u : z ≤ R.Z.val.sum := Multiset.le_sum_of_mem b
  exact (R.large b).trans_le (u.trans (Nat.le_add_left _ _))

def other (x : Tuple h) := univ.filter fun j => x j ∉ R.Z
def high (x : Tuple h) (Q : ℕ) := (R.other x).filter fun j => Q < x j
def reserved (x : Tuple h) := (univ \ R.other x).val.map x

theorem selected {x : Tuple h} {j} (e : j ∈ univ \ R.other x) : x j ∈ R.Z :=
  by_contra fun v => (mem_sdiff.mp e).2 (mem_filter.mpr ⟨mem_univ _,v⟩)

theorem reserved_size (x : Tuple h) : (R.reserved x).card = h - #(R.other x) := by
  rw [reserved,Multiset.card_map,← Finset.card_def,card_sdiff_of_subset (subset_univ _),
    card_univ,Fintype.card_fin]

theorem reserved_mem (x : Tuple h) (z : ℕ) (hz : z ∈ R.reserved x) : z ∈ R.Z := by
  obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hz
  exact R.selected hj

theorem split_sum (x : Tuple h) :
    ∑ j, x j = (∑ j ∈ R.other x, x j) + (R.reserved x).sum := by
  rw [← sum_add_sum_compl (R.other x),compl_eq_univ_sdiff]
  rfl

def index : ↥R.Z ≃ Fin (h-1) := Fintype.equivFinOfCardEq (by simpa using R.count)

def read (s : Option (Fin (h-1))) := s.elim 0 (fun j => (R.index.symm j).val)
def totalWord (s : Word h) := ∑ i, R.read (s i)
def letters (x : Tuple h) : Word h := fun i =>
  if e : x i ∈ R.Z then some (R.index ⟨x i,e⟩) else none

theorem decode (x : Tuple h) : R.totalWord (R.letters x) = (R.reserved x).sum := by
  change (∑ i, R.read (R.letters x i)) = ∑ i ∈ univ \ R.other x, x i
  rw [← sum_subset (subset_univ (univ \ R.other x))
    (f := fun i => R.read (R.letters x i)) (by
      intro j _ ne
      have a : x j ∉ R.Z := by
        intro v
        exact ne (mem_sdiff.mpr ⟨mem_univ _,fun b => (mem_filter.mp b).2 v⟩)
      rw [letters,dif_neg a]; rfl)]
  apply sum_congr rfl
  intro i hi
  simp only [letters,dif_pos (R.selected hi),read,Option.elim_some,Equiv.symm_apply_apply]

theorem gap {x : Tuple h} (q : ℕ → ℕ) (mono : Monotone q)
    (large : h * q h < ∑ i ∈ R.other x, x i) :
    ∃ i : Fin h, R.high x (q i.val) = R.high x (q (i.val+1)) ∧
      (R.high x (q i.val)).Nonempty := by
  have ne : (R.high x (q h)).Nonempty := by
    by_contra! e
    have k (i) (hi : i ∈ R.other x) : x i ≤ q h := by
      by_contra! hm
      have t : i ∈ R.high x (q h) := mem_filter.mpr ⟨hi,hm⟩
      rw [e] at t
      exact notMem_empty _ t
    have u := sum_le_card_nsmul (R.other x) x (q h) k
    rw [smul_eq_mul] at u
    exact not_le_of_gt large (u.trans
      (Nat.mul_le_mul_right _ (by simpa using card_le_univ (R.other x))))
  have dec {a b : ℕ} (e : a ≤ b) : R.high x (q b) ⊆ R.high x (q a) := by
    intro i hi
    obtain ⟨r,l⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨r,lt_of_le_of_lt (mono e) l⟩
  obtain ⟨i,r⟩ := stable_pair (fun j => R.high x (q j)) (fun j => dec (Nat.le_succ _)) ne
  exact ⟨i,r,ne.mono (dec i.isLt.le)⟩

end Rig

end
end RichBasis.Strict
