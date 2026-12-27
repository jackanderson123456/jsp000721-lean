import RichBasis.Threshold.Pass

/-!
# The forced representation is unique

Padding with zero lets us treat all lengths at once. A successful
representation has no padding, and all but the prescribed summand
are copies of the distinguished large element.
-/

namespace RichBasis.Threshold

open Finset ComplexConjugate
noncomputable section

open scoped Classical

variable {h k n p a z : ℕ} {A B : Set ℕ}

def special (h a z : ℕ) : Multiset ℕ := a ::ₘ Multiset.replicate (h-1) z

theorem special_len (hh : 1 ≤ h) : (special h a z).card = h := by
  rw [special,Multiset.card_cons,Multiset.card_replicate,Nat.sub_add_cancel hh]

theorem special_sum : (special h a z).sum = a + (h-1)*z := by
  rw [special,Multiset.sum_cons,Multiset.sum_replicate,smul_eq_mul]

theorem special_mem {u : ℕ} (e : u ∈ special h a z) : u = a ∨ u = z :=
  (Multiset.mem_cons.mp e).imp_right fun r => (Multiset.mem_replicate.mp r).2

theorem mem_special : a ∈ special h a z := Multiset.mem_cons_self _ _

def Pins (B : Set ℕ) (h a z : ℕ) : Prop :=
  ∀ T ∈ allReps B h (a+(h-1)*z), T = special h a z

theorem Pins.smaller (e : Pins B h a z) (sub : A ⊆ B) : Pins A h a z := by
  intro T ht
  obtain ⟨m,c,s⟩ := mem_allReps.mp ht
  exact e T (mem_allReps.mpr ⟨fun x hx => sub (m x hx),c,s⟩)

theorem Frame.pins (E : Frame h) (C : Arc h) [NeZero p] (f : Job h k (Mode h) → ZMod p)
    (small : ∀ u ∈ B, E.retains C f u) : Pins B h E.a E.z := by
  intro T ht
  obtain ⟨m,c,s⟩ := mem_allReps.mp ht
  obtain ⟨x,hx⟩ := exists_bag _ (pad_size c)
  have keep (i) : E.retains C f (x i) := by
    have xi : x i ∈ pad h T := hx ▸ (bag_mem.mpr ⟨i,rfl⟩ : x i ∈ bag x)
    rcases pad_mem xi with o|o
    · exact small _ (m _ o)
    · exact .inl (by rw [o]; exact Nat.zero_le _)
  have t : ∑ i, x i = E.y := by rw [← bag_sum,hx,pad_sum,s]; rfl
  obtain ⟨⟨j,hj⟩,pos⟩ := E.forced keep t
  have full : T.card = h := by
    by_contra hn
    have e : 0 ∈ pad h T := Multiset.mem_add.mpr
      (.inr (Multiset.mem_replicate.mpr ⟨by omega,rfl⟩))
    rw [← hx,bag_mem] at e
    obtain ⟨i,hi⟩ := e
    exact (pos i).ne' hi
  have one : (restSet x E.z).card ≤ 1 := by
    by_contra! many
    exact E.not_two keep t many
  have jin : j ∈ restSet x E.z := mem_filter.mpr
    ⟨mem_univ _,by rw [hj]; exact E.gt.ne⟩
  have other (i) (e : i ∈ univ.erase j) : x i = E.z := by
    by_contra ne
    have here : i ∈ restSet x E.z := mem_filter.mpr ⟨mem_univ _,ne⟩
    exact (mem_erase.mp e).1 (card_le_one.mp one i here j jin)
  have mapeq : (univ.erase j).val.map x =
      (univ.erase j).val.map (fun _ => E.z) := Multiset.map_congr rfl other
  have peel : (univ : Finset (Fin h)).val = j ::ₘ (univ.erase j).val :=
    (Multiset.cons_erase (show j ∈ (univ : Finset (Fin h)).val from mem_univ j)).symm
  have hb : bag x = T := by simpa [pad,full] using hx
  rw [← hb,bag,peel,Multiset.map_cons,hj,mapeq,Multiset.map_const',
    ← Finset.card_def,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  rfl

end
end RichBasis.Threshold
