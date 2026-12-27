import RichBasis.Rising.Lower

/-!
# Geometric criteria for deletion
-/

namespace RichBasis.Rising

open Finset Filter Powers
open Wide hiding World Layout Plan Block
open Wide.Size
open scoped Classical
noncomputable section
variable {m : ℕ}

namespace World
variable (w : World m)

variable {B : Set ℕ} {D : Prop} {L p i n : ℕ}

/-- What an arbitrary subbasis must supply at the selected test integers. -/
def Seen (B : Set ℕ) (i : ℕ) : Prop :=
  ∃ x ∈ B, w.Heavy (w.key i) x ∧ x ≤ w.target i ∧
    Candidate m (w.P.radius i) (wave (w.θ i) x)

def Bounded (B : Set ℕ) (p i : ℕ) (u : Key m) (x : ℕ) :=
  tag m x = post u ∧ ∀ j ≤ i, x + w.offset j ∈ B \ {p}

theorem ready {x : ℕ} {u : Key m} (h : w.Bounded B p i u x) (win : w.s.Window i n) :
    w.layout.Ready B p u x n := by
  refine ⟨h.1,fun j hj => h.2 j ?_⟩
  change w.offset j ≤ n at hj
  by_contra! e
  have := w.s.umono.monotone (show i+1 ≤ j from e)
  have := w.low j
  have := win.2
  omega

/-- Three locations of complete translates and the phase of a previously selected pin. -/
structure Access (B : Set ℕ) (p i : ℕ) : Prop where
  small : ∀ u : Key m, High u → ∃ x, x ≤ w.s.V i ∧ w.Bounded B p i u x
  upper : ∃ x, w.s.N i+3*w.s.U i ≤ x ∧ x ≤ w.s.N i+4*w.s.U i ∧
    w.Bounded B p i (pinKey m) x
  lower : ∀ g : Fin w.P.nets.q, ∃ x, 55*w.s.U i ≤ x ∧ x ≤ 56*w.s.U i ∧
    w.Bounded B p i (pinKey m) x ∧
    Near (turn m) (wave (w.θ i) x) (w.P.nets.shift g) (1/100)
  old : ∃ b : ℝ, 9*peak m ≤ b ∧ b ≤ 11*peak m ∧
    Near (turn m) (wave (w.θ i) p) b (1/100)

structure Rules : Prop where
  size : ∀ i x, w.Heavy (w.key i) x → x ≤ w.target i → x ≤ 60*w.s.U i
  force : ∀ B : Set ℕ, (∀ᶠ i : ℕ in atTop, w.Seen B i) →
    ∃ p ∈ B, 0 < p ∧ tag m p = post (pinKey m) ∧ w.layout.Spare B p ∧
      ∀ᶠ i : ℕ in atTop, w.Access B p i

theorem can_escape (r : w.layout.Red (n-p))
    (a : w.Access B p i) (win : w.s.Window i n) (large : L+p ≤ w.s.V i) :
    ∃ x, w.layout.Ready B p (pinKey m) x n ∧ L+x ≤ n ∧ ¬ w.layout.Sealed (n-x) := by
  obtain ⟨l,h⟩ := win
  have u := w.s.upos i
  have v := w.s.vu i
  have b := w.s.un i
  obtain ⟨x0,sx,rx⟩ := a.small _ (pin_high m)
  by_cases free : w.layout.Sealed (n-x0)
  · obtain ⟨lo,hi,_⟩ := w.sealed_loc free (i := i) (by omega) (by omega)
    have big (k : ℕ) (t : k + w.s.U i ≤ n) (e : w.layout.Sealed (n-k)) :=
      w.sealed_loc (i := i) e (by omega) (by omega)
    by_cases high : w.s.N i+6*w.s.U i < n
    · obtain ⟨x,lx,ux,kx⟩ := a.upper
      refine ⟨x,w.ready kx ⟨l,h⟩,by omega,fun e => ?_⟩
      have := (big _ (by omega) e).1
      omega
    have hm := real_m w.P.hm
    have hp := peak_large w.P.hm
    by_cases early : n+60*w.s.U i < w.s.N i
    · obtain ⟨g,_⟩ := w.P.nets.approx (pole m) (by unfold pole; linarith)
        (by unfold pole; linarith)
      obtain ⟨x,lx,ux,kx,_⟩ := a.lower g
      refine ⟨x,w.ready kx ⟨l,h⟩,by omega,fun e => ?_⟩
      have := (big _ (by omega) e).1
      omega
    obtain ⟨z,t,k⟩ := w.spectrum (i := i) r (by omega) (by omega)
    obtain ⟨b0,lb,ub,old⟩ := a.old
    have hu := w.P.radius_le i
    have bound : 7*peak m ≤ z+b0-peak m ∧ z+b0-peak m ≤ 13*peak m := by
      rcases k with ⟨e,f⟩|⟨e,f⟩ <;> constructor <;> linarith
    obtain ⟨g,lg,ug⟩ := w.P.nets.approx _ bound.1 bound.2
    obtain ⟨x,lx,ux,kx,xg⟩ := a.lower g
    refine ⟨x,w.ready kx ⟨l,h⟩,by omega,fun e => ?_⟩
    apply (big _ (by omega) e).2.2
    rw [w.phase_sub i (by omega : p ≤ n)] at t
    have f := (t.add old).sub xg
    rw [sub_add_cancel,← w.phase_sub i (by omega : x ≤ n)] at f
    exact f.move (by linarith) (by linarith)
  · exact ⟨x0,w.ready rx ⟨l,h⟩,by omega,free⟩

theorem delete (rules : w.Rules) (hb : w.layout.In B) (h : Works D B (m+1)) :
    ∃ p ∈ B, 0 < p ∧ Works D (B \ {p}) (m+1) := by
  obtain ⟨L,t⟩ := eventually_atTop.mp h
  have seen : ∀ᶠ i : ℕ in atTop, w.Seen B i := by
    apply (eventually_ge_atTop L).mono
    intro i hi
    obtain ⟨f,r⟩ := t (w.target i) (hi.trans (w.target_large i).le)
    obtain ⟨x,hx,b,l,k⟩ := (Layout.read_test w.P.hm (w.key_high i) (w.target_tag i) hb r).1
    exact ⟨x,hx,b,l,w.test_phase k (rules.size _ _ b l)⟩
  obtain ⟨p,hp,pos,tag,sp,g⟩ := rules.force B seen
  obtain ⟨J,gj⟩ := eventually_atTop.mp g
  refine ⟨p,hp,pos,Layout.removable w.P.hm hb h tag sp ?_ ?_⟩
  · intro K
    apply (w.s.windows (J+K)).mono
    rintro n ⟨i,hi,win⟩ v hv
    obtain ⟨x,lx,kx⟩ := (gj i (by omega)).small v hv
    have hiV : i ≤ w.s.V i := w.s.vmono.id_le i
    have := w.s.vu i
    have := win.1
    exact ⟨x,w.ready kx win,by omega⟩
  · intro K
    apply (w.s.windows (J+K+p)).mono
    rintro n ⟨i,hi,win⟩ r
    have hiV : i ≤ w.s.V i := w.s.vmono.id_le i
    exact w.can_escape r (gj i (by omega)) win (by omega)

theorem no_basis (rules : w.Rules) : ¬ ∃ B ⊆ w.A, Minimal Basis B (m+1) := by
  rintro ⟨B,sub,h,a⟩
  obtain ⟨p,hb,hp,r⟩ := w.delete rules (Layout.in_pad sub) (padded_iff.mp h)
  have inB := (Set.mem_insert_iff.mp hb).resolve_left hp.ne'
  have e : insert 0 B \ {p} = insert 0 (B \ {p}) := by
    ext x
    by_cases z : x = 0
    · subst x; simp [Ne.symm hp.ne']
    · simp [z]
  rw [e] at r
  exact a p inB (padded_iff.mpr r)

theorem no_exact (rules : w.Rules) : ¬ ∃ B ⊆ w.A, Minimal Exact B (m+1) := by
  rintro ⟨B,sub,h,a⟩
  obtain ⟨p,hb,_,r⟩ := w.delete rules (Layout.in_set sub) (exact_iff.mp h)
  exact a p hb (exact_iff.mpr r)

theorem no_distinct (rules : w.Rules) : ¬ ∃ B ⊆ w.A, Minimal Distinct B (m+1) := by
  rintro ⟨B,sub,h,a⟩
  obtain ⟨p,hb,_,r⟩ := w.delete rules (Layout.in_set sub) (distinct_iff.mp h)
  exact a p hb (distinct_iff.mpr r)

end World

end
end RichBasis.Rising
