import RichBasis.Powers.Pruning

/-!
# An upper bound along the test targets

Even when repetitions and shorter sums are allowed, every test
representation has full length and contains the current pin.
After removing it, all but one of the remaining m entries
determine the representation.
-/

namespace RichBasis.Powers

open Finset
noncomputable section
variable {m : ℕ}
open Threshold
variable {j : ℕ}

theorem test_support (hm : 2 ≤ m) {T : Multiset ℕ}
    (t : T ∈ allReps (A m) (m+1) (test m j)) :
    T.card = m+1 ∧ pin m j ∈ T := by
  obtain ⟨b,k,s⟩ := mem_allReps.mp t
  obtain ⟨f,e⟩ := exists_bag _ (pad_size k)
  have hf : Gives False (insert 0 (A m)) univ f (test m j) := by
    refine ⟨?_,by rw [← bag_sum,e,pad_sum,s],False.elim⟩
    intro i _
    have h : f i ∈ pad (m+1) T := e ▸ (bag_mem.mpr ⟨i,rfl⟩ : f i ∈ bag f)
    exact (pad_mem h).elim (fun hp => .inr (b _ hp)) Or.inl
  have hb := inside_pad (Set.Subset.rfl : A m ⊆ A m)
  have full : T.card = m+1 := by
    by_contra ne
    have z : 0 ∈ bag f := by
      rw [e,pad]
      exact Multiset.mem_add.mpr (.inr (Multiset.mem_replicate.mpr ⟨by omega,rfl⟩))
    obtain ⟨i,hi⟩ := bag_mem.mp z
    exact no_zero_test hm hb hf i hi
  obtain ⟨i,hi,_⟩ := forced hm hb hf
  have p : pin m j ∈ bag f := bag_mem.mpr ⟨i,hi⟩
  rw [e] at p
  exact ⟨full,(pad_mem p).resolve_right (by have := pin_large m j; omega)⟩

private theorem count_ordered (hm : 2 ≤ m) (n : ℕ) :
    (ordered (A m) m n).card ≤ (n+1)^(m-1) := by
  let i : Fin m := ⟨0,by omega⟩
  let l : Fin m := ⟨1,by omega⟩
  have ne : i ≠ l := by intro e; have : (0:ℕ) = 1 := congrArg Fin.val e; omega
  have c := two_free (Q := n+1) (ordered_sum (A m) m n) i l ne
    (fun x => x i) (fun _ hx => Nat.lt_succ_of_le ((ordered_sum _ _ _).bound hx _))
    (fun _ _ _ _ e _ => e)
  rw [show m-1 = m-2+1 by omega,pow_succ']
  exact c

theorem test_upper (hm : 2 ≤ m) (j : ℕ) :
    (allReps (A m) (m+1) (test m j)).card ≤ (test m j - pin m j + 1)^(m-1) := by
  let s := ordered (A m) m (test m j - pin m j)
  let cons (x : Tuple m) := pin m j ::ₘ bag x
  have sub : allReps (A m) (m+1) (test m j) ⊆ s.image cons := by
    intro T t
    obtain ⟨k,p⟩ := test_support hm t
    obtain ⟨b,_,hs⟩ := mem_allReps.mp t
    obtain ⟨U,rfl⟩ := Multiset.exists_cons_of_mem p
    rw [Multiset.card_cons] at k
    rw [Multiset.sum_cons] at hs
    obtain ⟨f,rfl⟩ := exists_bag U (show U.card = m by omega)
    refine mem_image.mpr ⟨f,mem_ordered.mpr ⟨?_,?_⟩,rfl⟩
    · intro i
      exact b _ (Multiset.mem_cons.mpr (.inr (bag_mem.mpr ⟨i,rfl⟩)))
    · rw [← bag_sum]
      omega
  exact (card_le_card sub).trans (card_image_le.trans (count_ordered hm _))

end
end RichBasis.Powers
