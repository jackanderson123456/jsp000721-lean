import RichBasis.Rising.Full

/-!
# Verification of the geometric hypotheses for every subbasis
-/

namespace RichBasis.Rising

open Finset Filter Powers
open Wide hiding World Layout Plan Block
open Wide.Size
open scoped Classical
noncomputable section
variable {m : ℕ}

open Design

namespace Site
variable (w : Site m)
variable {i j k v : ℕ}

variable {B : Set ℕ} {J : ℕ} {p : Tip}

theorem spare (s : ∀ i ≥ J, w.world.Seen B i) (h : J < p.1)
    (hp : tipOK m p) : w.world.layout.Spare B (w.tip p) := by
  intro u _ ne x hx
  change w.heavy u x at hx
  rcases hx with ⟨q,hq,e,rfl⟩|⟨a,_⟩|⟨a,_⟩
  · have g : w.P.ordinary q := ⟨hq,e ▸ ne⟩
    have l : J ≤ w.P.topAge p q - 1 := by unfold topAge; omega
    obtain ⟨F,k,r⟩ := w.together s (r := .inl (w.P.mate p q)) (t := .inr (.inr (p,q)))
      (w.P.mate_test g) ⟨hp,g⟩ rfl rfl l
    refine ⟨F.image (w.val (w.P.mate p q)),?_,?_⟩
    · have f : Set.InjOn (w.val (w.P.mate p q)) (↑F : Set ℕ) :=
        fun _ a _ b => w.val_inj _ (r _ a).1 (r _ b).1
      rwa [card_image_iff.mpr f]
    · intro z hz
      obtain ⟨v,a,rfl⟩ := mem_image.mp hz
      have tg : tag m (w.val (w.P.mate p q) v) = post (w.P.keyOf q.1) := w.val_tag _ _
      exact ⟨(r v a).2.1,_,(r v a).2.2,w.link_eq hp q v,
        (Wide.World.diff_tag g.2 tg (w.link_tag hp q v)).symm⟩
  · exact (ne a).elim
  · exact (ne a).elim

theorem ready_block (s : ∀ i ≥ J, w.world.Seen B i) (g : w.P.Group)
    (h : J ≤ i) (p0 : p.1 < i) (hg : High (w.P.groupKey g)) :
    ∃ v < cap m i,
      w.world.Bounded B (w.tip p) i (w.P.groupKey g) (w.base i (.inl g) v) := by
  obtain ⟨v,a,b⟩ := w.full (g := g) s h hg
  refine ⟨v,a,w.base_tag i (.inl g) v,?_⟩
  intro k hk
  refine ⟨b k hk,?_⟩
  have f : 400*w.s.N p.1 < w.base i (.inl g) v := w.point_late p0 (some (some (.inl g))) v
  have := w.tip_bound p
  change w.base i (.inl g) v + w.offset k ≠ w.tip p
  omega

theorem current_lower (i : ℕ) (g : Fin w.P.nets.q) (a : v < cap m i) :
    Near (turn m) (wave (w.θ i) (w.base i (.inl (.inr (some g))) v))
      (w.P.nets.shift g) (1/100) := by
  have t := w.base_near (le_refl i) (.inl (.inr (some g))) a
  rw [Design.baseAngle,if_pos (show ((i,.inl (.inr (some g)),v) : w.P.Index).1 = i from rfl)] at t
  exact t.mono (by linarith [w.P.tol_le])

theorem access (s : ∀ i ≥ J, w.world.Seen B i) (hp : tipOK m p) :
    ∀ᶠ i : ℕ in atTop, w.world.Access B (w.tip p) i := by
  apply ((eventually_ge_atTop J).and ((eventually_gt_atTop p.1).and (w.P.old_tip p))).mono
  rintro i ⟨h,f,u,t⟩
  constructor
  · intro z hz
    obtain ⟨v,_,r⟩ := w.ready_block s (.inl z) h f hz
    exact ⟨_,(w.small i z v).le,r⟩
  · obtain ⟨v,_,r⟩ := w.ready_block s (.inr none) h f (pin_high _)
    exact ⟨_,(w.upper i v).1,(w.upper i v).2,r⟩
  · intro g
    obtain ⟨v,a,r⟩ := w.ready_block s (.inr (some g)) h f (pin_high _)
    exact ⟨_,(w.lower i g v).1,(w.lower i g v).2,r,w.current_lower i g a⟩
  · exact ⟨_,u,t,(w.tip_near f.le hp).mono (by linarith [w.P.tol_le])⟩

theorem rules : w.world.Rules := by
  refine ⟨w.size,?_⟩
  intro B h
  obtain ⟨J,s⟩ := eventually_atTop.mp h
  obtain ⟨v,hp,a⟩ := w.has_pin s (Nat.lt_succ_self J)
  exact ⟨_,a,w.point_pos (J+1) (some none) v,w.tip_tag (J+1,v),
    w.spare s (Nat.lt_succ_self J) hp,w.access s hp⟩

end Site

end
end RichBasis.Rising
