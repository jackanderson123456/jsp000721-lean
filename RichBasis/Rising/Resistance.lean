import RichBasis.Rising.Support

/-!
# The cost of eliminating distinct representations
-/

namespace RichBasis.Rising

open Finset Filter Powers
open Wide hiding World Layout Plan Block
open Wide.Size
open scoped Classical
noncomputable section
variable {m : ℕ}

variable {A : Set ℕ} {n h : ℕ}

theorem meet_count (hm : 2 ≤ m) (pos : 0 ∉ A) (hn : 0 < n)
    {S : Finset (Finset ℕ)} (sub : S ⊆ reps A (m+1) n) (U : Finset ℕ)
    (hit : ∀ T ∈ S, ∃ x ∈ U, x ∈ T) :
    #S ≤ #U * n^(m-1) := by
  let V := U.erase 0
  have le : #V ≤ #U := card_le_card (erase_subset _ _)
  have hs : S.image Finset.val ⊆ allReps A (m+1) n := by
    intro T ht
    obtain ⟨F,hF,rfl⟩ := mem_image.mp ht
    obtain ⟨k,b,s⟩ := mem_reps.mp (sub hF)
    exact mem_allReps.mpr ⟨b,k.le,(Finset.sum_val F).trans s⟩
  have all : ∀ T ∈ S.image Finset.val, T.card = m+1 ∧ ∃ x ∈ V, x ∈ T := by
    intro T ht
    obtain ⟨F,hF,rfl⟩ := mem_image.mp ht
    obtain ⟨k,b,s⟩ := mem_reps.mp (sub hF)
    obtain ⟨x,hx,h⟩ := hit _ hF
    have g : x ≠ 0 := by rintro rfl; exact pos (b _ h)
    exact ⟨k,x,mem_erase.mpr ⟨g,hx⟩,h⟩
  rw [← card_image_of_injective S Finset.val_injective]
  exact (Site.count_transversal hm hn hs V (fun x hx => Nat.pos_of_ne_zero
    (mem_erase.mp hx).1) all).trans (Nat.mul_le_mul_right _ le)

theorem deletion_loss (hm : 2 ≤ m) (pos : 0 ∉ A) (hn : 0 < n)
    (U : Finset ℕ) :
    #(reps A (m+1) n) ≤ #(reps (A \ ↑U) (m+1) n) + #U*n^(m-1) := by
  let F := reps A (m+1) n
  let G := reps (A \ ↑U) (m+1) n
  have hit : ∀ T ∈ F \ G, ∃ x ∈ U, x ∈ T := by
    intro T h
    obtain ⟨a,b⟩ := mem_sdiff.mp h
    obtain ⟨k,g,y⟩ := mem_reps.mp a
    by_contra! bad
    exact b (mem_reps.mpr ⟨k,fun x hx => ⟨g x hx,fun u => bad x u hx⟩,y⟩)
  have ub := meet_count hm pos hn (S := F \ G) sdiff_subset U hit
  have t := card_sdiff_add_card F G
  have u : #F ≤ #(F ∪ G) := card_le_card subset_union_left
  change #F ≤ #G + _
  omega

/-- Use a maximal family. Its union meets every representation. -/
theorem matching_lower (hm : 2 ≤ m) (pos : 0 ∉ A) (hn : 0 < n) :
    ∃ E ⊆ reps A (m+1) n, (↑E : Set (Finset ℕ)).PairwiseDisjoint id ∧
      #(reps A (m+1) n) ≤ (#E*(m+1))*n^(m-1) := by
  let F := reps A (m+1) n
  let options := F.powerset.filter (fun E : Finset (Finset ℕ) => (↑E : Set (Finset ℕ)).PairwiseDisjoint id)
  have p : ∅ ∈ options := by simp [options,Set.PairwiseDisjoint]
  obtain ⟨E,u,v⟩ := exists_max_image options Finset.card ⟨_,p⟩
  obtain ⟨sub,d⟩ := mem_filter.mp u
  have subE := mem_powerset.mp sub
  have hit : ∀ T ∈ F, ∃ x ∈ E.biUnion id, x ∈ T := by
    intro T hT
    by_contra! bad
    have small (S) (h : S ∈ E) : Disjoint T S := by
      refine disjoint_left.mpr (fun x t s => ?_)
      exact bad x (mem_biUnion.mpr ⟨S,h,s⟩) t
    have nt : T ∉ E := by
      intro q
      have g := (mem_reps.mp hT).1
      have l := disjoint_self.mp (small T q)
      rw [l] at g
      simp at g
    have t : insert T E ∈ options := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hT subE),?_⟩
      intro S hs U hu ne
      rcases mem_insert.mp hs with rfl|a <;> rcases mem_insert.mp hu with rfl|b
      · exact (ne rfl).elim
      · exact small _ b
      · exact (small _ a).symm
      · exact d a b ne
    have e := v _ t
    rw [card_insert_of_notMem nt] at e
    omega
  have q : #(E.biUnion id) ≤ #E*(m+1) :=
    card_biUnion_le_card_mul E id (m+1) (fun _ e => (mem_reps.mp (subE e)).1.le)
  exact ⟨E,subE,d,(meet_count hm pos hn (Subset.refl F) _ hit).trans
    (Nat.mul_le_mul_right _ q)⟩

end
end RichBasis.Rising
