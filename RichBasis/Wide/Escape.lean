import RichBasis.Wide.Sealed
import RichBasis.Wide.Pin

/-!
# Escaping the last numerical obstruction

First use a fixed surviving block to locate the target near N.
A block just above N removes the upper fringe. A block near 55U
removes the lower fringe. Between these fringes the old pin must
obey the distinguished-arm phase restriction. A suitable block
near 55U now places the remainder in the forbidden packet phase.
-/

namespace RichBasis.Wide

open Finset Filter Powers
noncomputable section
variable {m : ℕ}

open Size
open scoped Classical

namespace World
variable (w : World m)

variable {B : Set ℕ} {D : Prop} {L p i n : ℕ}

theorem matching_shift (lo : w.s.N i ≤ n-p + 78*w.s.U i)
    (hi : n-p ≤ w.s.N i+9*w.s.U i) (le : p ≤ n)
    (r : w.layout.Red (n-p))
    (old : Near (turn m) (wave (w.θ i) p) (pole m+1) (1/100)) :
    ∃ g : Fin w.P.nets.q, ∀ v, w.mobile i (some g) v ≤ n →
      Near (turn m) (w.phase i (n-w.mobile i (some g) v)) (peak m) (3/20) := by
  obtain ⟨z,t,h⟩ := w.spectrum r lo hi
  have hu := w.P.radius_le i
  have hm := real_m w.P.hm
  have hp := peak_large w.P.hm
  have bound : 7*peak m ≤ z+(pole m+1)-peak m ∧ z+(pole m+1)-peak m ≤ 13*peak m := by
    unfold pole
    rcases h with ⟨a,b⟩|⟨a,b⟩ <;> constructor <;> linarith
  obtain ⟨g,lg,ug⟩ := w.P.nets.approx _ bound.1 bound.2
  refine ⟨g,fun v hv => ?_⟩
  rw [w.phase_sub i le] at t
  have f := (t.add old).sub (w.current_shift i g v)
  rw [sub_add_cancel,← w.phase_sub i hv] at f
  exact f.move (by linarith) (by linarith)

theorem can_escape (r : w.layout.Red (n-p))
    (old : Near (turn m) (wave (w.θ i) p) (pole m+1) (1/100))
    (avail : ∀ g, ∃ l, w.layout.Ready B p (pinKey m) (w.mobile i g l))
    (win : w.s.Window i n) (large : L+p ≤ w.s.V i)
    (lo : w.s.N i ≤ n+115*w.s.U i) (hi : n ≤ w.s.N i+17*w.s.U i) :
    ∃ x, w.layout.Ready B p (pinKey m) x ∧ L+x ≤ n ∧ ¬ w.layout.Sealed (n-x) := by
  obtain ⟨l,h⟩ := win
  have u := w.s.upos i
  have v := w.s.vu i
  have b := w.s.un i
  have big (k : ℕ) (a : k + w.s.U i ≤ n) (e : w.layout.Sealed (n-k)) :=
    w.sealed_loc (i := i) e (by omega) (by omega)
  have low (g : Fin w.P.nets.q) (z : Fin w.P.t) :
      55*w.s.U i ≤ w.mobile i (some g) z ∧ w.mobile i (some g) z ≤ 56*w.s.U i := by
    simpa using w.mobile_low i g z (show 0 < w.P.pinLen by unfold pinLen; omega)
  by_cases high : w.s.N i+6*w.s.U i < n
  · obtain ⟨v',ready⟩ := avail none
    have a := w.mobile_high i v' (show 0 < w.P.pinLen by unfold pinLen; omega)
    rw [mul_zero,add_zero] at a
    refine ⟨_,ready,by omega,fun e => ?_⟩
    have t := (big _ (by omega) e).1
    omega
  by_cases early : n+60*w.s.U i < w.s.N i
  · have r' := peak_large w.P.hm
    have h' := real_m w.P.hm
    obtain ⟨g,_⟩ := w.P.nets.approx (pole m) (by unfold pole; linarith)
      (by unfold pole; linarith)
    obtain ⟨v',ready⟩ := avail (some g)
    have a := low g v'
    refine ⟨_,ready,by omega,fun e => ?_⟩
    have t := (big _ (by omega) e).1
    omega
  obtain ⟨g,shift⟩ := w.matching_shift (by omega) (by omega) (by omega) r old
  obtain ⟨v',ready⟩ := avail (some g)
  have a := low g v'
  refine ⟨_,ready,by omega,fun e => ?_⟩
  exact (big _ (by omega) e).2.2 (shift v' (by omega))

theorem escape (hb : w.layout.In B) (t : From D B (m+1) L)
    (hp : tag m p = post (pinKey m))
    (old : ∀ᶠ i in atTop, Near (turn m) (wave (w.θ i) p) (pole m+1) (1/100)) (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, w.layout.Red (n-p) →
      ∃ x, w.layout.Ready B p (pinKey m) x ∧ K+x ≤ n ∧ ¬ w.layout.Sealed (n-x) := by
  obtain ⟨x,a⟩ := w.ready_all hb t hp _ (pin_high m)
  obtain ⟨J,hh⟩ := eventually_atTop.mp (old.and (w.ready_future hb t p))
  apply (w.s.windows (J+p+K+x)).mono
  rintro n ⟨i,hi,win⟩ r
  have large : i ≤ w.s.V i := w.s.vmono.id_le i
  have u := w.s.vu i
  obtain ⟨o,b⟩ := hh i (by omega)
  have l := win.1
  have h := win.2
  by_cases e : w.layout.Sealed (n-x)
  · obtain ⟨lo,up,_⟩ := w.sealed_loc e (i := i) (by omega) (by omega)
    exact w.can_escape r o b win (by omega) (by omega) (by omega)
  exact ⟨x,a,by omega,e⟩

theorem delete (hb : w.layout.In B) (h : Works D B (m+1)) :
    ∃ p ∈ B, 0 < p ∧ Works D (B \ {p}) (m+1) := by
  obtain ⟨L,t⟩ := eventually_atTop.mp h
  obtain ⟨v,hv⟩ := w.mobile_full hb (D := D) (L := L) t le_rfl none
  have tag := w.middle_tag L v
  exact ⟨w.middle L v,hv _ w.k_short,w.middle_pos L v,Layout.removable w.P.hm hb h tag
    (w.spare hb t hv) (w.ready_all hb t tag) (w.escape hb t tag (w.old_phase L none v))⟩

end World

end
end RichBasis.Wide
