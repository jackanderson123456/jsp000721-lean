import RichBasis.Wide.PacketCount
import RichBasis.Wide.Supply

/-!
# Uniform counts in all ranges

The first alternative pays for W choices at the coarse density.
The second pays for t choices in a fine test, or W in a broad test.
These two prices allow an arbitrary prescribed coefficient.
-/

namespace RichBasis.Wide

open Finset Filter Powers
noncomputable section
variable {m : ℕ}

open Size
open scoped Classical

namespace World
variable (w : World m)

variable {i n a q r : ℕ} {u : Key m} {X : Label m}

def Bound (n t q : ℕ) := t*q^(m-1) ≤ (reps w.A (m+1) n).card

theorem starter (u : Key m) (i : ℕ) :
    ∃ x, tag m x = post u ∧ ∀ k < w.P.W, x+w.d*k ∈ w.A ∧ x+w.d*k ≤ 2*w.s.V i := by
  have h : w.P.W ≤ w.P.K := by have := w.P.kw; omega
  by_cases high : High u
  · have wt : 0 < w.P.t := w.P.hw.trans w.P.tw
    let v : w.P.Stock := .inl ⟨0,wt⟩
    exact ⟨w.fixed u v,w.pos.label (.inl (u,v)),fun k hk =>
      ⟨w.fixed_mem high v (hk.trans_le h),(w.fixed_small u v i (hk.trans_le h)).2⟩⟩
  exact ⟨anchor u,(anchor_spec u).2.2,fun k hk =>
    ⟨w.low_mem high (hk.trans_le h),(w.low_small u i (hk.trans_le h)).2⟩⟩

theorem use_starter (i : ℕ) (hz : tag m a = post u)
    (ready : ∀ k < w.P.W, a+w.d*k ∈ w.A ∧ a+w.d*k ≤ 2*w.s.V i)
    (h : ∀ x, x ∈ w.A → tag m x = post u → x ≤ 2*w.s.V i →
      ∀ k < w.P.W, x = a+w.d*k → Family w.A m n q x) :
    w.Bound n w.P.W q := by
  apply combine (fun j : Fin w.P.W => a+w.d*j.val) _ (post u)
  · exact fun _ => (tag_shift w.cd _ _).trans hz
  · intro j
    obtain ⟨b,small⟩ := ready j j.isLt
    exact h _ b ((tag_shift w.cd _ _).trans hz) small _ j.isLt rfl
  · intro j k e
    exact Fin.ext (w.offset_inj a e)

theorem regular_count (win : w.s.Window i n) (hx : Core X)
    (e : stamp m (m+1) n = X + post u)
    (many : w.M*q ≤ width m n)
    (out : 100*(m+1)*w.s.N i < n ∨ X ≠ red m ∨
      n+110*w.s.U i ≤ w.s.N i ∨ w.s.N i+13*w.s.U i ≤ n) :
    w.Bound n w.P.W q := by
  obtain ⟨x,hx',ready⟩ := w.starter u i
  apply w.use_starter i hx' ready
  intro a ha ta small _ _ _
  have le := (w.s.card_start win small).1
  have he : stamp m m (n-a) = X := by rw [stamp_sub m m le,e,ta,add_sub_cancel_right]
  rcases lt_or_ge (100*(m+1)*w.s.N i) n with far|near
  · exact w.outside_count win ha ta small hx he many (.inl far)
  rcases out.resolve_left (not_lt.mpr near) with ne|low|high
  · obtain ⟨p,hp⟩ := some_free hx ne
    exact w.high_count win ha ta small hx he many near p (.inr hp)
  · rcases le_total (n-a+200*(m*w.s.U i)) (w.s.N i) with t|t
    · exact w.outside_count win ha ta small hx he many (.inr t)
    exact w.mixed_count win ha ta small hx he many near t (by omega)
  · have := w.s.vu i
    exact w.high_count win ha ta small hx he many near w.pivot (.inl (by omega))

theorem packet_count (hu : ¬High u) (e : stamp m (m+1) n = red m+post u)
    (near : n ≤ 100*(m+1)*w.s.N i) (lo : w.s.N i ≤ n+110*w.s.U i)
    (hi : n ≤ w.s.N i+13*w.s.U i)
    (out : ¬Near (turn m) (w.phase i (n-anchor u)) (peak m) (2/5))
    (many : w.M*q ≤ width m n) (big : w.P.W ≤ q) :
    w.Bound n w.P.W q := by
  have d : Dense m w.M (w.θ i) (slit m 1) :=
    (w.wide_dense i).mono (div_le_div_of_nonneg_right (by linarith [wide_le m]) (by positivity))
  obtain ⟨f,fi,p⟩ := d.many ((Nat.mul_le_mul_left _ big).trans many)
    (strip (u,Fin.last m)) (w.s.D i+w.bias i u) 0
  apply combine f fi (strip (u,Fin.last m)) (fun j => (p j).2.2.1)
  intro j
  exact w.packet_family hu e near lo hi out many (p j).2.2.1
    ⟨(p j).1,(p j).2.1,(p j).2.2.2⟩

theorem low_count (win : w.s.Window i n) (hu : ¬High u)
    (e : stamp m (m+1) n = red m+post u)
    (near : n ≤ 100*(m+1)*w.s.N i) (lo : w.s.N i ≤ n+110*w.s.U i)
    (hi : n ≤ w.s.N i+13*w.s.U i)
    (many : w.M*q ≤ width m n) (big : w.P.W ≤ q) :
    w.Bound n w.P.W q := by
  by_cases ph : Near (turn m) (w.phase i (n-anchor u)) (peak m) (2/5)
  · have h : w.P.W ≤ w.P.K := by have := w.P.kw; omega
    apply w.use_starter i (anchor_spec u).2.2
      (fun k hk => ⟨w.low_mem hu (hk.trans_le h),(w.low_small u i (hk.trans_le h)).2⟩)
    intro x hx tx small k hk eq
    have le := (w.s.card_start win small).1
    have he : stamp m m (n-x) = red m := by rw [stamp_sub m m le,e,tx,add_sub_cancel_right]
    apply w.stripe_count win hx tx small (core_red m) he (wide_pos m) (by linarith [wide_le m])
      (w.wide_dense i) many near (by omega)
    right
    subst x
    rw [← Nat.sub_sub,w.phase_sub i (by omega)]
    have a := ph.sub (w.low_track i hk)
    rw [sub_zero] at a
    exact a.mono (by norm_num)
  exact w.packet_count hu e near lo hi ph many big

theorem high_key_count (win : w.s.Window i n) (hu : High u)
    (e : stamp m (m+1) n = red m+post u)
    (near : n ≤ 100*(m+1)*w.s.N i) (hi : n ≤ w.s.N i+13*w.s.U i)
    (many : w.fee i*r ≤ width m n) :
    w.Bound n (w.quantity i) r := by
  obtain ⟨f,fi,h⟩ := w.supply hu i (w.phase i n)
  apply combine f fi (post u) (fun j => (h j).2.1)
  intro j
  obtain ⟨hx,tx,small,g⟩ := h j
  have le := (w.s.card_start win small).1
  have he : stamp m m (n-f j) = red m := by rw [stamp_sub m m le,e,tx,add_sub_cancel_right]
  apply w.stripe_count win hx tx small (core_red m) he (w.P.radius_pos i)
    (by linarith [w.P.radius_le i]) (w.dense_at i) many near (by omega)
  rw [w.phase_sub i le]
  exact g.imp_left fun t => ⟨le_rfl,t⟩

theorem lower (win : w.s.Window i n)
    (many : w.M*q ≤ width m n) (big : w.P.W ≤ q)
    (fine : w.fee i*r ≤ width m n) :
    w.Bound n w.P.W q ∨ w.Bound n (w.quantity i) r := by
  obtain ⟨u,h⟩ := choose_key (stamp m (m+1) n)
  let X := stamp m (m+1) n - post u
  have hx : Core X := h (.inl u) rfl
  have e : stamp m (m+1) n = X + post u := (sub_add_cancel _ _).symm
  by_cases c : 100*(m+1)*w.s.N i < n ∨ X ≠ red m ∨
      n+110*w.s.U i ≤ w.s.N i ∨ w.s.N i+13*w.s.U i ≤ n
  · exact .inl (w.regular_count win hx e many c)
  push Not at c
  obtain ⟨near,hr,lo,hi⟩ := c
  rw [hr] at e
  by_cases hu : High u
  · exact .inr (w.high_key_count win hu e near hi.le fine)
  exact .inl (w.low_count win hu e near lo.le hi.le many big)

end World

end
end RichBasis.Wide
