import RichBasis.Wide.StripeSum

/-!
# Full blocks in every subbasis

Every transversal of each prescribed family must meet the subbasis.
The contrapositive gives a full surviving block. On the fixed stock
the additional broad tests also force many survivors in every block.
-/

namespace RichBasis.Wide

open Finset Filter Powers
noncomputable section
variable {m : ℕ}

open Size
open scoped Classical

namespace World
variable (w : World m)

variable {B : Set ℕ} {D : Prop} {L i : ℕ}

theorem test_result (hb : w.layout.In B) (t : From D B (m+1) L)
    {a : w.P.Code} (e : w.P.run i = a) (big : L ≤ i) :
    (∃ s, ∃ k < w.P.K, w.fixed (w.P.key a) s + w.d*k ∈ B ∧
      Candidate m (w.P.rad (w.P.broad a)) (wave (w.θ i) (w.fixed (w.P.key a) s + w.d*k))) ∨
    (w.P.key a = pinKey m ∧ ∃ j ≤ i, ∃ g v, ∃ k < w.P.pinLen,
      w.mobile j g v + w.d*k ∈ B ∧ Candidate m (w.P.rad (w.P.broad a))
        (wave (w.θ i) (w.mobile j g v + w.d*k))) := by
  subst a
  obtain ⟨f,hf⟩ := t _ (big.trans (w.target_large i).le)
  obtain ⟨x,bx,hx,le,r⟩ :=
    (Layout.read_test w.P.hm (w.P.key_high _) (w.target_tag i) hb hf).1
  have small := w.test_phase r
  have vu := w.s.vu i
  rcases hx with ⟨s,k,hk,rfl⟩|⟨pk,j,g,v,k,hk,rfl⟩
  · have := w.fixed_small (w.P.key (w.P.run i)) s i hk
    exact .inl ⟨s,k,hk,bx,small (by omega)⟩
  have upper := w.target_spec i
  have large := w.s.large i
  have u := w.s.un i
  have pos := w.s.upos i
  rcases lt_trichotomy j i with h|h|h
  · have := w.old_mobile g v h hk
    exact .inr ⟨pk,j,h.le,g,v,k,hk,bx,small (by omega)⟩
  · subst j
    cases g with
    | some g =>
      have := w.mobile_low i g v hk
      exact .inr ⟨pk,i,le_rfl,some g,v,k,hk,bx,small (by omega)⟩
    | none => have := w.mobile_high i v hk; omega
  · have := w.s.earlier h
    have := w.s.vu j
    have := w.mobile_range j g v hk
    omega

theorem fixed_full (hb : w.layout.In B) (t : From D B (m+1) L) (u : Ordinary m) :
    ∃ l : Fin w.P.t, Block w.d w.P.K (w.fixed u.val (.inl l)) B := by
  classical
  by_contra h
  unfold Block at h
  push Not at h
  choose j hj hj' using h
  let f : w.P.Cross := fun l => ⟨j l,hj l⟩
  let a : w.P.Code := .inl (u,.inl f)
  let i := w.P.job a L
  have e : w.P.run i = a := w.P.run_job _ _
  rcases w.test_result hb t e (w.P.job_lt a L).le with ⟨s,k,hk,bx,c⟩|⟨p,_⟩
  · have g := w.fixed_track i u.val s hk
    rw [e] at g
    obtain ⟨l,rfl,rfl⟩ := w.P.fixed_cross u f hk g c
    exact hj' l bx
  · exact u.property.2 p

theorem mobile_full (hb : w.layout.In B) (t : From D B (m+1) L) (big : L ≤ i)
    (g : w.P.Group) : ∃ l, Block w.d w.P.pinLen (w.mobile i g l) B := by
  classical
  by_contra h
  unfold Block at h
  push Not at h
  choose j hj hj' using h
  let f : w.P.CrossP := fun l => ⟨j l,hj l⟩
  let a : w.P.Code := .inr (g,f)
  let r := w.P.job a i
  have e : w.P.run r = a := w.P.run_job _ _
  rcases w.test_result hb t e (big.trans (w.P.job_lt a i).le) with
    ⟨s,k,hk,_,c⟩|⟨_,b,le,q,v,k,hk,bx,c⟩
  · have p := w.fixed_track r (pinKey m) s hk
    rw [e] at p
    exact w.P.fixed_not_moving g f hk p c
  · have p := w.mobile_track le q v hk
    obtain ⟨eq,eq',eq''⟩ := w.P.mobile_cross v e hk p c
    have ef : b = i := eq.trans (w.P.age_job a i)
    rw [ef,eq',eq''] at bx
    exact hj' v bx

theorem fixed_several (hb : w.layout.In B) (t : From D B (m+1) L) (u : Ordinary m)
    (v : w.P.Stock) :
    ∃ f : Fin (windowCount m) → ℕ, Function.Injective f ∧
      ∀ l, f l < w.P.K ∧ w.fixed u.val v + w.d*f l ∈ B := by
  have step (l : Fin (windowCount m)) : ∃ k < w.P.K, w.fixed u.val v + w.d*k ∈ B ∧
      -(2*wide m) ≤ -(w.P.mid l*w.P.step)+k*w.P.step ∧
      -(w.P.mid l*w.P.step)+k*w.P.step ≤ 2*wide m := by
    let a : w.P.Code := .inl (u,.inr (v,l))
    let i := w.P.job a L
    have e : w.P.run i = a := w.P.run_job _ _
    rcases w.test_result hb t e (w.P.job_lt a L).le with ⟨s,k,hk,bx,c⟩|⟨p,_⟩
    · have g := w.fixed_track i u.val s hk
      rw [e] at g
      obtain ⟨rfl,a'⟩ := w.P.fixed_broad u v l hk g c
      exact ⟨k,hk,bx,a'⟩
    · exact (u.property.2 p).elim
  choose f le mem lo hi using step
  refine ⟨f,?_,fun l => ⟨le l,mem l⟩⟩
  intro j k e
  rcases lt_trichotomy j k with h|h|h
  · exact (w.P.broad_disjoint h (lo k) (e ▸ hi j)).elim
  · exact h
  · exact (w.P.broad_disjoint h (lo j) (e.symm ▸ hi k)).elim

end World

end
end RichBasis.Wide
