import RichBasis.Threshold.Screen

/-!
# Excluding the targeted sum

All occurrences are indexed, so these arguments include repeated
summands. A proper selection of the h positions must miss some row.
-/

namespace RichBasis.Threshold

open Finset ComplexConjugate
noncomputable section

open scoped Classical

variable {h k p : ℕ} {M : Type} [NeZero p]

namespace Screen

variable {D : Screen h M} {C : Arc h} {f : Job h k M → ZMod p} {x : Tuple h}

theorem omitted {s : Finset (Fin h)} (hs : s.card < h) (a : Fin h → Fin h) :
    ∃ b : Fin h, ∀ i ∈ s, a i ≠ b := by
  by_contra! e
  have sub : univ ⊆ s.image a := fun b _ => by
    obtain ⟨i,hi,r⟩ := e b
    exact mem_image.mpr ⟨i,hi,r⟩
  have le := (card_le_card sub).trans card_image_le
  rw [card_univ,Fintype.card_fin] at le
  omega

theorem reject_aux (m : M) {s : Finset (Fin h)} (ns : 1 ≤ s.card)
    (l : Fin h → Shade h k) (b : Fin h) (miss : ∀ i ∈ s, (l i).1 ≠ b)
    (pass : ∀ i ∈ s, ∀ j, reads j (l i) → (D.gate j).cutoff ≤ x i →
      C.accepts (f j) ((D.gate j).test.atValue (x i)))
    (large : ∀ i ∈ s, (D.aux m).cutoff ≤ x i) :
    (∑ i ∈ s, (D.aux m).test.atValue (x i)) ≠ 0 := by
  let j : Job h k M := (some (b,m),fun i => (l i).2)
  have sh : s.card ≤ h := by simpa using card_le_univ s
  apply C.prevents (f j) _ _ ns sh
  intro i hi
  exact pass i hi j ⟨miss i hi,i,rfl⟩ (large i hi)

theorem reject_part (m : M) {s : Finset (Fin h)} (ns : 1 ≤ s.card)
    (sh : s.card < h) (ok : ∀ i ∈ s, D.allowed C f (x i))
    (large : ∀ i ∈ s, (D.aux m).cutoff ≤ x i) :
    (∑ i ∈ s, (D.aux m).test.atValue (x i)) ≠ 0 := by
  obtain ⟨i₀,h₀⟩ := card_pos.mp ns
  obtain ⟨a,_⟩ := ok _ h₀
  have ex (i) : ∃ l : Shade h k, i ∈ s → ∀ j, reads j l → (D.gate j).cutoff ≤ x i →
      C.accepts (f j) ((D.gate j).test.atValue (x i)) := by
    by_cases e : i ∈ s
    · obtain ⟨l,hl⟩ := ok i e
      exact ⟨l,fun _ => hl⟩
    · exact ⟨a,fun h => (e h).elim⟩
  choose l hl using ex
  obtain ⟨b,hb⟩ := omitted sh fun i => (l i).1
  exact reject_aux m ns l b hb hl large

theorem reject_full (m : M) (plain : D.aux m = ⟨0,direct h D.y D.pos⟩)
    (ok : ∀ i, D.allowed C f (x i)) : (∑ i, x i) ≠ D.y := by
  intro he
  unfold allowed at ok
  choose l hl using ok
  have zero : ∑ i, (direct h D.y D.pos).atValue (x i) = 0 := by
    rw [direct_sum,he,sub_self,mul_zero]
  let rows := fun i => (l i).1
  have full : 1 ≤ (univ : Finset (Fin h)).card := by rw [card_univ,Fintype.card_fin]; exact D.pos
  by_cases sur : Function.Surjective rows
  · have inj := (Finite.injective_iff_surjective (f := rows)).mpr sur
    obtain ⟨v,hv⟩ := Function.surjective_iff_hasRightInverse.mp sur
    let t : Pattern h k := fun i => (l (v i)).2
    have same (i) : t (l i).1 = (l i).2 := by
      change (l (v (rows i))).2 = _
      rw [inj (hv (rows i))]
    apply C.prevents (f (none,t)) univ (fun i => (direct h D.y D.pos).atValue (x i))
      full (by simp) _ zero
    intro i _
    exact hl i (none,t) (same i) (Nat.zero_le _)
  · unfold Function.Surjective at sur
    push Not at sur
    obtain ⟨b,hb⟩ := sur
    apply reject_aux (D := D) (C := C) (f := f) (x := x) m full l b
      (fun i _ => hb i) (fun i _ => hl i) (fun _ _ => by rw [plain]; exact Nat.zero_le _)
    rwa [plain]

end Screen

end
end RichBasis.Threshold
