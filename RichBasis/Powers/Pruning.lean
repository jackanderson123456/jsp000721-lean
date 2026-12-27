import RichBasis.Powers.Repair
import RichBasis.Threshold.Tuples

/-!
# Pin deletion with and without repetitions

The criterion is uniform in the choice of the subbasis. Its
eventual thresholds need not be uniform across subbases.
-/

namespace RichBasis.Powers

open Finset
noncomputable section
variable {m : ℕ}
open Filter
variable {D : Prop} {B : Set ℕ} {n h : ℕ} {J : Set ℕ}

def dropPins (m : ℕ) (B J : Set ℕ) := B \ pin m '' J

theorem criterion (hm : 2 ≤ m) (hb : Inside B m) (w : Works D B (m+1)) :
    Works D (dropPins m B J) (m+1) ↔ J.Finite := by
  constructor
  · intro h
    have inB : Inside (dropPins m B J) m := fun x hx => hb x hx.1
    obtain ⟨l,hl⟩ := eventually_atTop.mp (pins_late hm inB h)
    apply (Set.finite_Iio l).subset
    intro i hi
    exact lt_of_not_ge (fun h => (hl i h).2 ⟨i,hi,rfl⟩)
  · intro hf
    have stay : Retain m B (dropPins m B J) := by
      refine fun a ha hn => ⟨ha,?_⟩
      rintro ⟨j,_,e⟩
      exact hn j e.symm
    obtain ⟨l,hl⟩ := hf.bddAbove
    apply repair hm hb stay w
    apply ((pins_late hm hb w).and (eventually_gt_atTop l)).mono
    rintro i ⟨hi,hg⟩
    refine ⟨hi,?_⟩
    rintro ⟨j,hj,eq⟩
    have ji := (pin_strict m).injective eq
    exact hg.not_ge (ji ▸ (show j ≤ l from hl hj))

theorem exact_iff : Exact B h ↔ Works False B h := by
  constructor
  · intro a
    apply a.mono
    rintro n ⟨T,ha,k,e⟩
    obtain ⟨f,rfl⟩ := Threshold.exists_bag T k
    exact ⟨f,fun j _ => ha _ (Threshold.bag_mem.mpr ⟨j,rfl⟩),e,False.elim⟩
  · intro a
    apply Filter.Eventually.mono a
    rintro n ⟨f,hf⟩
    refine ⟨Threshold.bag f,?_,Threshold.bag_card _,hf.2.1⟩
    intro x hx
    obtain ⟨j,rfl⟩ := Threshold.bag_mem.mp hx
    exact hf.1 j (mem_univ _)

theorem padded_iff : Basis B h ↔ Works False (insert 0 B) h := by
  constructor
  · intro a
    apply exact_iff.mp
    apply a.mono
    rintro n ⟨T,ha,k,e⟩
    refine ⟨Threshold.pad h T,?_,Threshold.pad_size k,(Threshold.pad_sum _).trans e⟩
    intro x hx
    exact (Threshold.pad_mem hx).elim (fun u => .inr (ha _ u)) Or.inl
  · intro w
    apply Filter.Eventually.mono w
    rintro n ⟨f,hf⟩
    let I := univ.filter fun i => f i ≠ 0
    refine ⟨I.val.map f,?_,?_,?_⟩
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hx
      obtain ⟨ui,ne⟩ := mem_filter.mp (show i ∈ I from hi)
      exact (Set.mem_insert_iff.mp (hf.1 i ui)).resolve_left ne
    · rw [Multiset.card_map,← card_def]
      exact (card_filter_le _ _).trans (by simp)
    · change (∑ i ∈ I, f i) = n
      apply Eq.trans _ hf.2.1
      apply sum_subset (filter_subset _ _)
      intro i hi hn
      by_contra h
      exact hn (mem_filter.mpr ⟨hi,h⟩)


theorem distinct_iff : Distinct B h ↔ Works True B h := by
  constructor
  · intro a
    apply a.mono
    rintro n ⟨s,hs⟩
    obtain ⟨k,b,e⟩ := mem_reps.mp hs
    let u : Fin h ≃ s := (equivFinOfCardEq k).symm
    refine ⟨fun j => (u j).val,fun j _ => b _ (u j).property,?_,?_⟩
    · have q := u.sum_comp (fun x => x.val)
      exact q.trans ((sum_coe_sort s id).trans e)
    · exact fun _ => (Subtype.val_injective.comp u.injective).injOn
  · intro w
    apply Filter.Eventually.mono w
    rintro n ⟨f,hf⟩
    have inj : Function.Injective f :=
      fun i j e => hf.2.2 trivial (mem_univ i) (mem_univ j) e
    refine ⟨univ.image f, mem_reps.mpr ⟨?_,?_,?_⟩⟩
    · rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact hf.1 _ hi
    · rw [sum_image inj.injOn]
      exact hf.2.1

theorem least (hm : 2 ≤ m) : ¬ Basis (A m) m := by
  intro h
  obtain ⟨N,hN⟩ := eventually_atTop.mp (padded_iff.mp h)
  obtain ⟨f,hf⟩ := hN (test m N) (test_large m N).le
  let F : Fin (m+1) → ℕ := Fin.cons 0 f
  have u : Gives False (insert 0 (A m)) univ F (test m N) := by
    refine ⟨?_,?_,False.elim⟩
    · intro i _
      cases i using Fin.cases with
      | zero => exact Set.mem_insert _ _
      | succ i => simpa [F] using hf.1 i (mem_univ _)
    · rw [Fin.sum_univ_succ]
      simpa [F] using hf.2.1
  exact no_zero_test hm (inside_pad (Set.Subset.rfl)) u 0 rfl

theorem zero_outside (m : ℕ) (J : Set ℕ) : 0 ∉ pin m '' J := by
  rintro ⟨j,_,h⟩
  have := pin_large m j
  omega

theorem drop_pad (m : ℕ) (B J : Set ℕ) :
    dropPins m (insert 0 B) J = insert 0 (dropPins m B J) := by
  ext x
  simp only [dropPins,Set.mem_sdiff,Set.mem_insert_iff]
  by_cases e : x = 0
  · subst x
    exact ⟨fun _ => .inl rfl, fun _ => ⟨.inl rfl,zero_outside m J⟩⟩
  · simp [e]

theorem basis_criterion (hm : 2 ≤ m) (sub : B ⊆ A m) (h : Basis B (m+1)) :
    Basis (dropPins m B J) (m+1) ↔ J.Finite := by
  rw [padded_iff,← drop_pad]
  exact criterion hm (inside_pad sub) (padded_iff.mp h)

theorem exact_criterion (hm : 2 ≤ m) (sub : B ⊆ A m) (h : Exact B (m+1)) :
    Exact (dropPins m B J) (m+1) ↔ J.Finite :=
  exact_iff.trans (criterion hm (inside sub) (exact_iff.mp h))

theorem distinct_criterion (hm : 2 ≤ m) (sub : B ⊆ A m) (h : Distinct B (m+1)) :
    Distinct (dropPins m B J) (m+1) ↔ J.Finite :=
  distinct_iff.trans (criterion hm (inside sub) (distinct_iff.mp h))

theorem late_of_basis (hm : 2 ≤ m) (sub : B ⊆ A m) (h : Basis B (m+1)) :
    ∀ᶠ j in atTop, pin m j ∈ B := by
  apply (pins_late hm (inside_pad sub) (padded_iff.mp h)).mono
  intro j hj
  exact (Set.mem_insert_iff.mp hj).resolve_left (by have := pin_large m j; omega)

private theorem nonminimal (hm : 2 ≤ m) {R : Set ℕ → ℕ → Prop}
    (weak : ∀ {B}, R B (m+1) → Basis B (m+1))
    (crit : ∀ {B J}, B ⊆ A m → R B (m+1) → (R (dropPins m B J) (m+1) ↔ J.Finite)) :
    ¬ ∃ B ⊆ A m, Minimal R B (m+1) := by
  rintro ⟨B,sub,w,bad⟩
  obtain ⟨j,hj⟩ := (late_of_basis hm sub (weak w)).exists
  have stay := (crit sub w).mpr (Set.finite_singleton j)
  apply bad _ hj
  simpa [dropPins] using stay

theorem no_minimal (hm : 2 ≤ m) : ¬ ∃ B ⊆ A m, Minimal Basis B (m+1) :=
  nonminimal hm (fun w => w) (fun sub w => basis_criterion hm sub w)

theorem no_minimal_exact (hm : 2 ≤ m) : ¬ ∃ B ⊆ A m, Minimal Exact B (m+1) :=
  nonminimal hm (fun w => w.basis) (fun sub w => exact_criterion hm sub w)

theorem no_minimal_distinct (hm : 2 ≤ m) : ¬ ∃ B ⊆ A m, Minimal Distinct B (m+1) :=
  nonminimal hm (fun w => w.basis) (fun sub w => distinct_criterion hm sub w)

end
end RichBasis.Powers
