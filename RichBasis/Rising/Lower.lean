import RichBasis.Rising.Families

/-!
# Growth faster than every fixed coefficient for the same set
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

variable {i n a q r : ℕ} {u : Key m} {X : Label m}

def Bound (n t q : ℕ) := t*q^(m-1) ≤ (reps w.A (m+1) n).card


def Store (i t : ℕ) : Prop :=
  t ≤ i ∧ ∀ u : Key m, High u → ∀ δ : ℝ, ∃ f : Fin t → ℕ, Function.Injective f ∧
    ∀ j, 0 < f j ∧ tag m (f j) = post u ∧ f j ≤ 2*w.s.V i ∧ w.Heavy u (f j) ∧
      Good m (w.P.radius i) (δ-wave (w.θ i) (f j))

variable {t : ℕ}

theorem use_low (ht : t ≤ i) (hu : ¬High u)
    (h : ∀ x, x ∈ w.A → tag m x = post u → x ≤ 2*w.s.V i →
      ∀ k < t, x = anchor u+w.offset k → Family w.A m n q x) :
    w.Bound n t q := by
  apply combine (fun j : Fin t => anchor u+w.offset j.val) _ (post u)
  · exact fun _ => (w.offset_tag _ _).trans (anchor_spec u).2.2
  · intro j
    exact h _ (w.low_mem hu j.val) ((w.offset_tag _ _).trans (anchor_spec u).2.2)
      (w.low_small u (j.isLt.trans_le ht)).2 _ j.isLt rfl
  · intro j k e
    exact Fin.ext (w.inc.injective (Nat.add_left_cancel e))

theorem use_high (s : w.Store i t) (hu : High u) (δ : ℝ)
    (h : ∀ x, x ∈ w.A → tag m x = post u → x ≤ 2*w.s.V i →
      Good m (w.P.radius i) (δ-wave (w.θ i) x) → Family w.A m n q x) :
    w.Bound n t q := by
  obtain ⟨f,inj,g⟩ := s.2 u hu δ
  apply combine f inj (post u) (fun j => (g j).2.1)
  intro j
  obtain ⟨hp,e,small,mem,g'⟩ := g j
  exact h _ (w.layout.put_heavy hu hp e mem) e small g'

theorem use_any (s : w.Store i t) (u : Key m)
    (h : ∀ x, x ∈ w.A → tag m x = post u → x ≤ 2*w.s.V i → Family w.A m n q x) :
    w.Bound n t q := by
  by_cases hu : High u
  · exact w.use_high s hu 0 (fun x a b c _ => h x a b c)
  exact w.use_low s.1 hu (fun x a b c _ _ _ => h x a b c)

theorem regular_count (s : w.Store i t) (win : w.s.Window i n) (hx : Core X)
    (e : stamp m (m+1) n = X + post u)
    (many : w.M*q ≤ width m n)
    (out : 100*(m+1)*w.s.N i < n ∨ X ≠ red m ∨
      n+110*w.s.U i ≤ w.s.N i ∨ w.s.N i+13*w.s.U i ≤ n) :
    w.Bound n t q := by
  apply w.use_any s u
  intro a ha ta small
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
    (many : w.M*q ≤ width m n) (big : t ≤ q) :
    w.Bound n t q := by
  have d : Dense m w.M (w.θ i) (slit m 1) :=
    (w.wide_dense i).mono (div_le_div_of_nonneg_right (by linarith [wide_le m]) (by positivity))
  obtain ⟨f,fi,p⟩ := d.many ((Nat.mul_le_mul_left _ big).trans many)
    (strip (u,Fin.last m)) (w.s.D i+w.bias i u) 0
  apply combine f fi (strip (u,Fin.last m)) (fun j => (p j).2.2.1)
  intro j
  exact w.packet_family hu e near lo hi out many (p j).2.2.1
    ⟨(p j).1,(p j).2.1,(p j).2.2.2⟩

theorem low_count (s : w.Store i t) (win : w.s.Window i n) (hu : ¬High u)
    (e : stamp m (m+1) n = red m+post u)
    (near : n ≤ 100*(m+1)*w.s.N i) (lo : w.s.N i ≤ n+110*w.s.U i)
    (hi : n ≤ w.s.N i+13*w.s.U i)
    (many : w.M*q ≤ width m n) (big : t ≤ q) :
    w.Bound n t q := by
  by_cases ph : Near (turn m) (w.phase i (n-anchor u)) (peak m) (2/5)
  · apply w.use_low s.1 hu
    intro x hx tx small k hk eq
    have le := (w.s.card_start win small).1
    have he : stamp m m (n-x) = red m := by rw [stamp_sub m m le,e,tx,add_sub_cancel_right]
    apply w.stripe_count win hx tx small (core_red m) he (wide_pos m) (by linarith [wide_le m])
      (w.wide_dense i) many near (by omega)
    right
    subst x
    rw [← Nat.sub_sub,w.phase_sub i (by omega)]
    have a := ph.sub (w.low_track i (hk.le.trans s.1))
    rw [sub_zero] at a
    exact a.mono (by norm_num)
  exact w.packet_count hu e near lo hi ph many big

theorem high_key_count (s : w.Store i t) (win : w.s.Window i n) (hu : High u)
    (e : stamp m (m+1) n = red m+post u)
    (near : n ≤ 100*(m+1)*w.s.N i) (hi : n ≤ w.s.N i+13*w.s.U i)
    (many : w.M*q ≤ width m n) :
    w.Bound n t q := by
  apply w.use_high s hu (w.phase i n)
  intro x hx tx small g
  have le := (w.s.card_start win small).1
  have he : stamp m m (n-x) = red m := by rw [stamp_sub m m le,e,tx,add_sub_cancel_right]
  apply w.stripe_count win hx tx small (core_red m) he (w.P.radius_pos i)
    (by linarith [w.P.radius_le i]) (w.dense_at i) many near (by omega)
  rw [w.phase_sub i le]
  exact g.imp_left fun t => ⟨le_rfl,t⟩

theorem lower (s : w.Store i t) (win : w.s.Window i n)
    (many : w.M*q ≤ width m n) (big : t ≤ q) :
    w.Bound n t q := by
  obtain ⟨u,h⟩ := choose_key (stamp m (m+1) n)
  let X := stamp m (m+1) n - post u
  have hx : Core X := h (.inl u) rfl
  have e : stamp m (m+1) n = X + post u := (sub_add_cancel _ _).symm
  by_cases c : 100*(m+1)*w.s.N i < n ∨ X ≠ red m ∨
      n+110*w.s.U i ≤ w.s.N i ∨ w.s.N i+13*w.s.U i ≤ n
  · exact w.regular_count s win hx e many c
  push Not at c
  obtain ⟨near,hr,lo,hi⟩ := c
  rw [hr] at e
  by_cases hu : High u
  · exact w.high_key_count s win hu e near hi.le many
  exact w.low_count s win hu e near lo.le hi.le many big


def Stocked : Prop := ∀ t : ℕ, ∀ᶠ i : ℕ in atTop, w.Store i t

theorem nat_lower (h : w.Stocked) (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, c*n^(m-1) ≤ (reps w.A (m+1) n).card := by
  let k := amount m c w.M + 1
  obtain ⟨j,s⟩ := eventually_atTop.mp (h k)
  apply ((w.s.windows j).and (eventually_ge_atTop (rate m*w.M*k))).mono
  rintro n ⟨⟨i,hi,win⟩,many⟩
  have big := bins_ge w.mp many
  have pay := scale_bound w.mp (show 1 ≤ bins m n w.M from (show 1 ≤ k by unfold k; omega).trans big) c
  exact pay.trans ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans
    (w.lower (s i hi) win (afford m n w.M) big))

theorem distinct (h : w.Stocked) : Distinct w.A (m+1) := by
  apply ((w.nat_lower h 1).and (eventually_gt_atTop 0)).mono
  rintro n ⟨le,hn⟩
  exact card_pos.mp ((show 0 < 1*n^(m-1) by positivity).trans_le le)

theorem unbounded_ratio (h : w.Stocked) :
    ∀ C : ℝ, ∀ᶠ n : ℕ in atTop,
      C * (n:ℝ)^(m-1) ≤ ((reps w.A (m+1) n).card : ℝ) := by
  intro C
  obtain ⟨c,e⟩ := exists_nat_gt C
  apply (w.nat_lower h c).mono
  intro n hn
  exact (mul_le_mul_of_nonneg_right e.le (by positivity : 0 ≤ (n:ℝ)^(m-1))).trans
    (by exact_mod_cast hn)

end World

end
end RichBasis.Rising
