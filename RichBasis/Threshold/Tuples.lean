import RichBasis.Threshold.Fibers
import RichBasis.Problem
import Mathlib.Data.List.OfFn

/-!
# Padded and ordered representations

The input count uses multisets of at most h summands and may include
zero. Encode each such multiset by a padded tuple and its original
length. Discarding all tuples with an entry at most R then costs at
most h(R+1)(n+1)^(h-2).
-/

namespace RichBasis.Threshold

open Finset ComplexConjugate
noncomputable section

open scoped Classical

variable {h n R : ℕ} {A : Set ℕ}

/-- Forget the ordering of a tuple. -/
def bag (x : Tuple h) : Multiset ℕ := univ.val.map x

theorem bag_mem {x : Tuple h} {a : ℕ} : a ∈ bag x ↔ ∃ i, x i = a := by
  rw [bag,Multiset.mem_map]
  simp

theorem bag_sum (x : Tuple h) : (bag x).sum = ∑ i, x i := rfl

theorem bag_card (x : Tuple h) : (bag x).card = h := by
  rw [bag,Multiset.card_map,← Finset.card_def,card_univ,Fintype.card_fin]

theorem exists_bag (T : Multiset ℕ) (len : T.card = h) :
    ∃ x : Tuple h, bag x = T := by
  have e : T.toList.length = h := by simpa using len
  rw [← e]
  exact ⟨T.toList.get, by rw [bag,Fin.univ_val_map,List.ofFn_get,Multiset.coe_toList]⟩

def pad (h : ℕ) (T : Multiset ℕ) := T + Multiset.replicate (h-T.card) 0

theorem pad_mem {T : Multiset ℕ} {a : ℕ} (e : a ∈ pad h T) : a ∈ T ∨ a = 0 :=
  (Multiset.mem_add.mp e).imp_right fun r => (Multiset.mem_replicate.mp r).2

theorem pad_size {T : Multiset ℕ} (le : T.card ≤ h) : (pad h T).card = h := by
  rw [pad,Multiset.card_add,Multiset.card_replicate,Nat.add_sub_of_le le]

theorem pad_sum (T : Multiset ℕ) : (pad h T).sum = T.sum := by
  simp [pad,Multiset.sum_replicate]

def ordered (A : Set ℕ) (h n : ℕ) : Finset (Tuple h) :=
  (Fintype.piFinset fun _ : Fin h => range (n+1)).filter fun x =>
    (∀ i, x i ∈ A) ∧ ∑ i, x i = n

theorem mem_ordered {x : Tuple h} :
    x ∈ ordered A h n ↔ (∀ i, x i ∈ A) ∧ ∑ i, x i = n := by
  rw [ordered,mem_filter]
  refine ⟨And.right,fun hu => ⟨Fintype.mem_piFinset.mpr (fun i => ?_),hu⟩⟩
  apply mem_range.mpr
  rw [← hu.2]
  exact Nat.lt_succ_of_le (single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (mem_univ i))

theorem ordered_sum (A : Set ℕ) (h n : ℕ) : Sums (ordered A h n) n :=
  fun _ hx => (mem_ordered.mp hx).2

theorem padding_bound (A : Set ℕ) (h n : ℕ) :
    (allReps A h n).card ≤ (h+1) * (ordered (insert 0 A) h n).card := by
  let f (e : ℕ × Tuple h) := bag e.2 - Multiset.replicate (h-e.1) 0
  have sub : allReps A h n ⊆ ((range (h+1)) ×ˢ (ordered (insert 0 A) h n)).image f := by
    intro T hT
    obtain ⟨m,c,s⟩ := mem_allReps.mp hT
    obtain ⟨x,ex⟩ := exists_bag _ (pad_size c)
    refine mem_image.mpr ⟨(T.card,x),mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le c),mem_ordered.mpr ⟨?_,?_⟩⟩,?_⟩
    · intro i
      have xi : x i ∈ pad h T := ex ▸ (bag_mem.mpr ⟨i,rfl⟩ : x i ∈ bag x)
      exact (pad_mem xi).elim (fun r => Or.inr (m _ r)) Or.inl
    · change ∑ i, x i = n
      rw [← bag_sum,ex,pad_sum,s]
    · change bag x - Multiset.replicate (h-T.card) 0 = T
      rw [ex,pad,Multiset.add_sub_cancel_right]
  exact (card_le_card sub).trans (card_image_le.trans (by rw [card_product,card_range]))

def fresh (A : Set ℕ) (R h n : ℕ) := ordered {a ∈ A | R < a} h n

theorem mem_fresh {x : Tuple h} :
    x ∈ fresh A R h n ↔ (∀ i, x i ∈ A ∧ R < x i) ∧ ∑ i, x i = n := mem_ordered

theorem fresh_sum (A : Set ℕ) (R h n : ℕ) : Sums (fresh A R h n) n :=
  ordered_sum _ _ _

theorem prefix_loss (A : Set ℕ) (hh : 2 ≤ h) (R n : ℕ) :
    (ordered (insert 0 A) h n).card ≤
      (fresh A R h n).card + h*(R+1)*(n+1)^(h-2) := by
  let s := ordered (insert 0 A) h n
  let d (i : Fin h) := s.filter fun x => x i ≤ R
  have cost (i) : (d i).card ≤ (R+1)*(n+1)^(h-2) := by
    let j : Fin h := if i.val = 0 then ⟨1,hh⟩ else ⟨0,by omega⟩
    have ne : i ≠ j := by
      intro he
      have he' : i.val = j.val := congrArg Fin.val he
      unfold j at he'
      split at he' <;> simp only at he' <;> omega
    exact two_free ((ordered_sum _ _ _).subset (filter_subset _ _)) i j ne (fun x => x i)
      (fun _ hx => Nat.lt_succ_of_le (mem_filter.mp hx).2) (fun _ _ _ _ e _ => e)
  have sub : s ⊆ fresh A R h n ∪ univ.biUnion d := by
    intro x hx
    by_cases e : ∃ i, x i ≤ R
    · obtain ⟨i,hi⟩ := e
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hx,hi⟩⟩)
    · obtain ⟨m,t⟩ := mem_ordered.mp hx
      refine mem_union_left _ (mem_fresh.mpr ⟨fun i => ?_,t⟩)
      have b : R < x i := not_le.mp fun l => e ⟨i,l⟩
      exact ⟨(Set.mem_insert_iff.mp (m i)).resolve_left (by omega),b⟩
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    (card_biUnion_le.trans ?_) _))
  have e := sum_le_sum (s := univ) fun i _ => cost i
  rwa [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,← mul_assoc] at e

end
end RichBasis.Threshold
