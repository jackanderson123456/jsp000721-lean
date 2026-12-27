import RichBasis.Strict.Pass

/-!
# A strict cover and a unique representation among all short multisets
-/

namespace RichBasis.Strict

open Finset Threshold
noncomputable section
open scoped Classical


variable {h k n p a : ℕ} {A B : Set ℕ}

def Locked (B : Set ℕ) (h a n : ℕ) : Prop :=
  ∃ F : Finset ℕ, a ∈ F ∧ #F = h ∧ ∀ T ∈ allReps B h n, T = F.val

theorem Locked.smaller (e : Locked B h a n) (sub : A ⊆ B) : Locked A h a n := by
  obtain ⟨F,m,k,s⟩ := e
  refine ⟨F,m,k,?_⟩
  intro T ht
  obtain ⟨x,c,r⟩ := mem_allReps.mp ht
  exact s T (mem_allReps.mpr ⟨fun i h => sub (x i h),c,r⟩)

theorem Rig.full (E : Rig h) : #(insert E.a E.Z) = h := by
  rw [card_insert_of_notMem E.out,E.count]
  have := E.hh
  omega

theorem Rig.locks (E : Rig h) (C : Arc h) [NeZero p] (f : Job h k (TestMode h) → ZMod p)
    (small : ∀ u ∈ B, E.retains C f u) : Locked B h E.a E.y := by
  refine ⟨insert E.a E.Z,mem_insert_self _ _,E.full,?_⟩
  intro T ht
  obtain ⟨m,c,s⟩ := mem_allReps.mp ht
  obtain ⟨x,hx⟩ := exists_bag _ (pad_size c)
  have keep (i) : E.retains C f (x i) := by
    have xi : x i ∈ pad h T := hx ▸ (bag_mem.mpr ⟨i,rfl⟩ : x i ∈ bag x)
    rcases pad_mem xi with o|o
    · exact small _ (m _ o)
    · exact .inl (by rw [o]; exact Nat.zero_le _)
  have t : ∑ i, x i = E.y := by rw [← bag_sum,hx,pad_sum,s]
  have b := E.forced keep t
  rw [hx] at b
  have full : T.card = h := by
    by_contra hn
    have e : 0 ∈ pad h T := Multiset.mem_add.mpr
      (.inr (Multiset.mem_replicate.mpr ⟨by omega,rfl⟩))
    rw [b,Multiset.mem_cons] at e
    rcases e with v|v
    · exact E.pos.ne v
    · exact (Nat.not_lt_zero _) (E.large v)
  simpa [pad,full,E.out] using b

def Covers (B : Set ℕ) (h n : ℕ) := (reps B h n).Nonempty

theorem Covers.move (e : Covers B h n) (sm : ∀ x ∈ B, x ≤ n → x ∈ A) :
    Covers A h n := by
  obtain ⟨T,t⟩ := e
  obtain ⟨k,m,s⟩ := mem_reps.mp t
  refine ⟨T,mem_reps.mpr ⟨k,fun x hx => sm x (m x hx) ?_,s⟩⟩
  exact (single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx).trans_eq s

theorem special_covers (E : Rig h) (ha : E.a ∈ B) (hz : ∀ z ∈ E.Z, z ∈ B) :
    Covers B h E.y := by
  refine ⟨insert E.a E.Z,mem_reps.mpr ⟨E.full,?_,?_⟩⟩
  · intro u hu
    rcases mem_insert.mp hu with rfl|g
    · exact ha
    · exact hz _ g
  · rw [sum_insert E.out,Rig.y,Finset.sum_val]; rfl

theorem tuple_covers {x : Tuple h} (m : ∀ i, x i ∈ B) (s : ∑ i, x i = n)
    (inj : Function.Injective x) : Covers B h n := by
  refine ⟨univ.image x,mem_reps.mpr ⟨?_,?_,?_⟩⟩
  · rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  · intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact m _
  · rw [sum_image inj.injOn]; exact s

end
end RichBasis.Strict
