import RichBasis.Wide.Blocks

/-!
# Choosing the point to delete

The middle of a full moving block can absorb any displacement
between two positions in one fixed block. This is the only place
where we need moving blocks to be longer.
-/

namespace RichBasis.Wide

open Finset Filter Powers
noncomputable section
variable {m : ℕ}

open Size
open scoped Classical

namespace World
variable (w : World m)

variable {B : Set ℕ} {D : Prop} {L j i p : ℕ}

def middle (j : ℕ) (v : Fin w.P.t) := w.mobile j none v + w.d*w.P.K

theorem middle_tag (j : ℕ) (v : Fin w.P.t) :
    tag m (w.middle j v) = post (pinKey m) := w.mobile_tag _ _ _ _

theorem k_short : w.P.K < w.P.pinLen := by unfold pinLen; omega

theorem middle_pos (j : ℕ) (v : Fin w.P.t) : 0 < w.middle j v := by
  unfold middle
  have := w.s.upos j
  have := w.mobile_range j none v w.k_short
  omega

theorem diff_tag {u : Key m} (ne : u ≠ pinKey m)
    {a b : ℕ} (x : tag m a = post u) (y : tag m b = post (pinKey m)) : a ≠ b := by
  rintro rfl
  have e := x.symm.trans y
  have g := private_key (core_red m) (clean_private (clean_red m) (pinKey m).2)
    (s := .inl u) (core_red m) (congrArg (red m + ·) e)
  exact ne g

theorem spare (hb : w.layout.In B) (t : From D B (m+1) L) {v : Fin w.P.t}
    (full : Block w.d w.P.pinLen (w.mobile j none v) B) :
    w.layout.Spare B (w.middle j v) := by
  intro u hu ne q hq
  rcases hq with ⟨s,k,hk,rfl⟩|⟨eq,_⟩
  · obtain ⟨f,inj,h⟩ := w.fixed_several hb t ⟨u,hu,ne⟩ s
    let g := fun l => w.fixed u s + w.d*f l
    have gi : Function.Injective g := (w.offset_inj _).comp inj
    refine ⟨univ.image g,?_,?_⟩
    · rw [card_image_of_injective _ gi,card_univ,Fintype.card_fin,windowCount]
      omega
    · intro x hx
      obtain ⟨l,_,rfl⟩ := mem_image.mp hx
      let r := w.P.K+k-f l
      have hfl := (h l).1
      have hr : r < w.P.pinLen := by unfold r pinLen; omega
      refine ⟨(h l).2,_,full r hr,?_,?_⟩
      · have ar : r + f l = w.P.K + k := by unfold r; omega
        have e := congrArg (w.d * ·) ar
        rw [Nat.mul_add,Nat.mul_add] at e
        unfold middle g
        omega
      · exact (diff_tag ne (w.fixed_tag u s (f l)) (w.mobile_tag j none v r)).symm
  · exact (ne eq).elim

theorem ready_later (hb : w.layout.In B) (t : From D B (m+1) L) (big : L ≤ i)
    (hp : p < 55*w.s.U i) (g : w.P.Group) :
    ∃ v, w.layout.Ready B p (pinKey m) (w.mobile i g v) := by
  obtain ⟨v,full⟩ := w.mobile_full hb t big g
  refine ⟨v,w.mobile_base _ _ _,?_⟩
  intro k hk
  change k < w.P.K at hk
  have h := hk.trans w.k_short
  have lo := (w.mobile_range i g v h).1
  exact ⟨full _ h, (hp.trans_le lo).ne'⟩

theorem ready_future (hb : w.layout.In B) (t : From D B (m+1) L) (p : ℕ) :
    ∀ᶠ i : ℕ in atTop, ∀ g : w.P.Group, ∃ v, w.layout.Ready B p (pinKey m) (w.mobile i g v) := by
  apply (eventually_gt_atTop (L+p)).mono
  intro i hi g
  have h : i ≤ w.s.U i := w.s.umono.id_le i
  exact w.ready_later hb t (by omega) (by omega) g

theorem ready_all (hb : w.layout.In B) (t : From D B (m+1) L)
    (hp : tag m p = post (pinKey m)) :
    ∀ u : Key m, High u → ∃ x, w.layout.Ready B p u x := by
  intro u hu
  by_cases e : u = pinKey m
  · subst u
    obtain ⟨i,hi⟩ := (w.ready_future hb t p).exists
    obtain ⟨l,hl⟩ := hi none
    exact ⟨_,hl⟩
  obtain ⟨l,hl⟩ := w.fixed_full hb t ⟨u,hu,e⟩
  refine ⟨w.fixed u (.inl l),w.pos.label (.inl (u,.inl l)),?_⟩
  intro k hk
  exact ⟨hl k hk,diff_tag e (w.fixed_tag _ _ _) hp⟩

end World

end
end RichBasis.Wide
