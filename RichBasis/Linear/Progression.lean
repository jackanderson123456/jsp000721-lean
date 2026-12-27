import RichBasis.Linear.Residues

/-!
# Counting unordered sets along a progression

Fix a first summand. For each admissible second summand we have a
representation unless two terms coincide. The union of the supports
of all genuine triples has size at most three times their count.
-/

namespace RichBasis.Linear

open Finset

set_option maxRecDepth 5000

theorem count_progression {a m l q : ℕ} (ba : a ∈ A)
    (h : ∀ i < q, l+377*i ∈ A ∧ l+377*i ≤ m ∧ m-(l+377*i) ∈ A) :
    q ≤ (reps A 3 (a+m)).card * 3 + 3 := by
  let S := reps A 3 (a+m)
  let U := S.biUnion id
  have hu : U.card ≤ S.card * 3 :=
    card_biUnion_le_card_mul S id 3 (fun _ ht => (mem_reps.mp ht).1.le)
  let T := insert a (insert (m-a) (insert (m/2) U))
  have ht : T.card ≤ S.card * 3 + 3 := by
    have h₁ := card_insert_le (m/2) U
    have h₂ := card_insert_le (m-a) (insert (m/2) U)
    have h₃ := card_insert_le a (insert (m-a) (insert (m/2) U))
    unfold T
    omega
  have hq : (range q).card ≤ T.card := by
    apply card_le_card_of_injOn (fun i => l+377*i)
    · intro i hi
      obtain ⟨bx,le,by'⟩ := h i (mem_range.mp hi)
      let x := l+377*i
      let y := m-x
      have e : x+y = m := by unfold y x; omega
      change x ∈ T
      simp only [T,mem_insert]
      by_cases ax : a = x
      · exact .inl ax.symm
      by_cases ay : a = y
      · exact .inr (.inl (by omega))
      by_cases xy : x = y
      · exact .inr (.inr (.inl (by omega)))
      right; right; right
      apply mem_biUnion.mpr
      refine ⟨{a,x,y},mem_reps.mpr ⟨?_,?_,?_⟩,?_⟩
      · simp [ax,ay,xy]
      · change x ∈ A at bx
        change y ∈ A at by'
        simp [ba,bx,by']
      · rw [sum_insert (by simp [ax,ay]),sum_insert (by simp [xy]),sum_singleton]
        omega
      · simp
    · intro i _ j _ h'
      change l+377*i = l+377*j at h'
      omega
  rw [card_range] at hq
  exact hq.trans ht

/-- A convenient integer formulation on one scale. -/
def Rich (j n : ℕ) : Prop := scale j ≤ 400000 * (reps A 3 n).card

/-- An interval of width 1/200 of a scale is long enough. -/
theorem strip {a j m lo hi t b : ℕ} (ba : a ∈ A) (ht : t < 29) (hb : b < 13)
    (width : 200*lo + scale j ≤ 200*hi)
    (fill : ∀ x, lo ≤ x → x ≤ hi → tag x = t → col x = b →
      x ∈ A ∧ x ≤ m ∧ m-x ∈ A) : Rich j (a+m) := by
  have sp := scale_min j
  obtain ⟨l,hl,ul,tl,cl⟩ := locate lo ht hb
  have h : scale j / 100000 ≤ (reps A 3 (a+m)).card * 3 + 3 := by
    apply count_progression (l := l) ba
    intro i hi'
    exact fill _ (by omega) (by omega) ((jump l i).1.trans tl) ((jump l i).2.trans cl)
  unfold Rich
  omega

theorem avoid_colour (m : ℕ) : ∃ b < 13, b ≠ 0 ∧ b ≠ col m := by
  by_cases h : col m = 1
  · exact ⟨2,by decide,by decide,by omega⟩
  · exact ⟨1,by decide,by decide,Ne.symm h⟩

/-- A supply of small representatives used as fixed terms. -/
theorem small_stock : ∀ b < 13, ∃ a ≤ 2 * scale 0, a ∈ A ∧ tag a = 0 ∧ col a ≠ b := by
  intro b _
  obtain ⟨v,hv,ne⟩ : ∃ v < 13, v ≠ b := by
    by_cases h : b = 1
    · exact ⟨2,by decide,by omega⟩
    · exact ⟨1,by decide,Ne.symm h⟩
  obtain ⟨a,lo,hi,t,c⟩ := locate (scale 0) (by decide : 0 < 29) hv
  have sp := scale_min 0
  exact ⟨a,by omega,dense_mem t ⟨0,.inl ⟨lo,by omega,by intro; omega⟩⟩,t,c ▸ ne⟩

theorem small_terms (t : ℕ) (ht : t ∈ labels) :
    ∃ a ≤ 2000 * scale 0, a ∈ A ∧ tag a = t := by
  have split : ∀ i ∈ labels, i = 0 ∨ i = 5 ∨ i ∈ controls ∨ i ∈ wings := by decide
  have sp := scale_min 0
  rcases split t ht with h|h|h|h
  · subst t
    obtain ⟨a,lo,hi,r,_⟩ := locate (scale 0) (by decide : 0 < 29) (by decide : 1 < 13)
    exact ⟨a,by omega,dense_mem r ⟨0,.inl ⟨lo,by omega,by intro; omega⟩⟩,r⟩
  · subst t
    exact ⟨pin 0,by unfold pin; omega,pin_mem 0,(pin_data 0).1⟩
  · obtain ⟨r,_,_,hi⟩ := tag_anchor h
    exact ⟨_,by omega,anchor_mem h,r⟩
  · have data : ∀ i ∈ wings, i < 29 ∧ colour i < 13 := by decide
    obtain ⟨u,v⟩ := data t h
    obtain ⟨a,lo,hi,r,c⟩ := locate (1000*scale 0) u v
    exact ⟨a,by omega,wing_mem h r c (fun _ => ⟨0,.inl ⟨by omega,by omega⟩⟩),r⟩

end RichBasis.Linear
