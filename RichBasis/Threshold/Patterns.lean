import RichBasis.Threshold.Fibers

/-!
# Templates and the number of constraints affecting one of them

A type consists of a row and a shade. A template assigns one shade to
each row. The main constraint with word w reads (i,w i). An auxiliary
constraint omits one whole row and reads all shades occurring in w on
the remaining rows. In either case a constraint has no effect on a
template if its word has no shade in common with the template.
-/

namespace RichBasis.Threshold

open Finset ComplexConjugate
noncomputable section

open scoped Classical

abbrev Pattern (h k : ℕ) := Fin h → Fin k
abbrev Shade (h k : ℕ) := Fin h × Fin k
abbrev Kind (h : ℕ) (M : Type) := Option (Fin h × M)
abbrev Job (h k : ℕ) (M : Type) := Kind h M × Pattern h k

variable {h k : ℕ} {M : Type}

theorem patterns_card : Fintype.card (Pattern h k) = k^h := by
  simp [Pattern]

def shares (w t : Pattern h k) := ∃ i j, w i = t j

theorem shares_symm {w t : Pattern h k} (h : shares w t) : shares t w := by
  obtain ⟨i,j,e⟩ := h
  exact ⟨j,i,e.symm⟩

theorem same_shade (j : Fin h) (a : Fin k) :
    ((univ : Finset (Pattern h k)).filter fun t => t j = a).card ≤ k^(h-1) := by
  let U (i : Fin h) := if i = j then {a} else (univ : Finset (Fin k))
  have sub : (univ.filter (fun t : Pattern h k => t j = a)) ⊆ Fintype.piFinset U := by
    intro t ht
    apply Fintype.mem_piFinset.mpr
    intro i
    have e := (mem_filter.mp ht).2
    by_cases d : i = j
    · simp [U,d,e]
    · simp [U,d]
  apply (card_le_card sub).trans
  rw [Fintype.card_piFinset,← mul_prod_erase _ _ (mem_univ j)]
  have hu : (U j).card = 1 := by simp [U]
  rw [hu,one_mul]
  have e : ∏ i ∈ univ.erase j, (U i).card = ∏ _ ∈ (univ.erase j), k :=
    prod_congr rfl fun i hi => by simp [U,(mem_erase.mp hi).1]
  rw [e,prod_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]

def overlap (h k : ℕ) := h*h*k^(h-1)

theorem overlap_bound (w : Pattern h k) :
    ((univ : Finset (Pattern h k)).filter (shares w)).card ≤ overlap h k := by
  let S (e : Fin h × Fin h) := (univ : Finset (Pattern h k)).filter fun t => t e.2 = w e.1
  have sub : univ.filter (shares w) ⊆ univ.biUnion S := by
    intro t ht
    obtain ⟨i,j,e⟩ := (mem_filter.mp ht).2
    exact mem_biUnion.mpr ⟨(i,j),mem_univ _,mem_filter.mpr ⟨mem_univ _,e.symm⟩⟩
  apply (card_le_card sub).trans
  have b := card_biUnion_le_card_mul univ S (k^(h-1))
    (fun r _ => same_shade r.2 (w r.1))
  simpa only [overlap,card_univ,Fintype.card_prod,Fintype.card_fin] using b

def reads (j : Job h k M) (a : Shade h k) : Prop :=
  match j.1 with
  | none => j.2 a.1 = a.2
  | some (b,_) => a.1 ≠ b ∧ ∃ i, j.2 i = a.2

def chosen (j : Job h k M) (t : Pattern h k) : Prop := j.1 = none ∧ j.2 = t

def positions (u : Fin h) (j : Job h k M) (t : Pattern h k) : Finset (Fin h) :=
  univ.filter fun i => reads j (i,t i) ∧ (chosen j t → i ≠ u)

theorem skipped (u : Fin h) (j : Job h k M) (t : Pattern h k) :
    ∃ i, i ∉ positions u j t := by
  obtain ⟨_|⟨b,m⟩,w⟩ := j
  · by_cases e : w = t
    · refine ⟨u,fun h => ?_⟩
      exact (mem_filter.mp h).2.2 ⟨rfl,e⟩ rfl
    · obtain ⟨i,hi⟩ : ∃ i, w i ≠ t i := by
        by_contra! d
        exact e (funext d)
      exact ⟨i,fun h => hi (mem_filter.mp h).2.1⟩
  · exact ⟨b,fun h => (mem_filter.mp h).2.1.1 rfl⟩

theorem positions_empty {u : Fin h} {j : Job h k M} {t : Pattern h k}
    (h : ¬ shares j.2 t) : positions u j t = ∅ := by
  apply eq_empty_of_forall_notMem
  intro i hi
  have e := (mem_filter.mp hi).2.1
  obtain ⟨_|⟨b,m⟩,w⟩ := j
  · exact h ⟨i,i,e⟩
  · obtain ⟨l,hl⟩ := e.2
    exact h ⟨l,i,hl⟩

theorem selected_positions (u : Fin h) (t : Pattern h k) (i : Fin h) (hi : i ≠ u) :
    i ∈ positions (M := M) u (none,t) t :=
  mem_filter.mpr ⟨mem_univ _,rfl,fun _ => hi⟩

theorem jobs_card [Fintype M] :
    Fintype.card (Job h k M) = Fintype.card (Kind h M) * k^h := by
  rw [Fintype.card_prod,patterns_card]

theorem touches_bound [Fintype M] (U : Finset (Job h k M)) (t : Pattern h k) :
    (U.filter fun j => shares j.2 t).card ≤ Fintype.card (Kind h M) * overlap h k := by
  have sub : (U.filter fun j => shares j.2 t) ⊆
      (univ : Finset (Kind h M)) ×ˢ (univ.filter (shares t)) := by
    intro j hj
    exact mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,shares_symm (mem_filter.mp hj).2⟩⟩
  apply (card_le_card sub).trans
  rw [card_product,card_univ]
  exact Nat.mul_le_mul_left _ (overlap_bound t)

end
end RichBasis.Threshold
