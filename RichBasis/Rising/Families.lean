import RichBasis.Rising.Geometry

/-!
# Counting in the ordinary ranges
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

variable {n i a q M : ℕ} {u : Key m} {X : Label m} {ε t : ℝ}

def Fit (i n : ℕ) (X : Label m) (j : Fin m) (x : ℕ) : Prop :=
  w.s.V i ≤ x ∧ x ≤ n ∧ (Free X j ∨ w.OpenAt i j x)

theorem FitMem (win : w.s.Window i n) (hx : Core X) {x : ℕ} {j : Fin m}
    (e : tag m x = axis X j) (fit : w.Fit i n X j x) : x ∈ w.A := by
  have hp := (w.s.vpos i).trans_le fit.1
  refine Layout.put_arm hx hp e (fun b c => ?_)
  exact w.stripe_local fit.1 (fit.2.1.trans win.2.le)
    (fit.2.2.resolve_left (fun h => h ⟨b,c⟩))

theorem arm_count (win : w.s.Window i n) (ha : a ∈ w.A) (ts : tag m a = post u)
    (le : a ≤ n) (hx : Core X) (e : stamp m m (n-a) = X)
    (p : Fin m) (b : ℕ) (d : Dense m M (w.θ i) ε) (many : M*q ≤ width m n)
    (free : ∀ j, j ≠ p → ∀ x, b < x → x ≤ b+width m n →
      Near (turn m) (wave (w.θ i) x) t ε → w.Fit i n X j x)
    (pivot : ∀ k, (m-1)*(b+1) ≤ k → k ≤ (m-1)*(b+width m n) →
      Near (turn m) (wave (w.θ i) k) ((m-1:ℕ)*t) ((m-1:ℕ)*ε) →
      k ≤ n-a ∧ w.Fit i n X p (n-a-k)) :
    Family w.A m n q a := by
  apply count_slots (b := b) (t₀ := t) w.P.hm (axis X) p ha le (axis_inj hx)
    (fun j => by rw [ts]; exact arm_not_special w.P.hm (axis_arm hx j) (.inl u))
    ((sum_axes hx).trans e.symm) d many
  · intro j hj x l r eq g
    exact w.FitMem win hx eq (free _ hj _ l r g)
  · intro k l r g
    obtain ⟨le',h⟩ := pivot k l r g
    exact ⟨le',fun lab => w.FitMem win hx lab h⟩

theorem outside_count (win : w.s.Window i n) (ha : a ∈ w.A) (ts : tag m a = post u)
    (small : a ≤ 2*w.s.V i) (hx : Core X) (e : stamp m m (n-a) = X)
    (many : w.M*q ≤ width m n)
    (out : 100*(m+1)*w.s.N i < n ∨ n-a + 200*(m*w.s.U i) ≤ w.s.N i) :
    Family w.A m n q a := by
  have box := w.s.self_box win small
  have vt := w.s.vpos i
  have le := (w.s.card_start win small).1
  have bound (j x) (lo : n ≤ 5*(m*x)) (hi : x ≤ n) (mx : m*x ≤ n-a+m*width m n) :
      w.Fit i n X j x := by
    refine ⟨w.s.box_lower win lo,hi,.inr ?_⟩
    rcases lt_or_ge (100*(m+1)*w.s.N i) n with far|near
    · exact .inr (.inl (w.s.far_high far lo))
    have t := out.resolve_left (not_lt.mpr near)
    have t1 : width m n ≤ w.s.V i := w.s.local_width near
    have t2 := Nat.mul_le_mul_left m t1
    have t3 := Nat.mul_le_mul_left m
      (show w.s.V i ≤ w.s.U i by have := w.s.vu i; omega)
    exact .inl (by omega)
  apply w.arm_count (t := 0) win ha ts le hx e w.pivot ((n-a)/m) (w.wide_dense i) many
  · intro j _ x l r _
    obtain ⟨a,b,c⟩ := box.free l r
    exact bound j x a b c
  · intro k l r _
    obtain ⟨a,b,c,d⟩ := box.pivot l r
    exact ⟨a,bound _ _ b c (by omega)⟩

theorem high_count (win : w.s.Window i n) (ha : a ∈ w.A) (ts : tag m a = post u)
    (small : a ≤ 2*w.s.V i) (hx : Core X) (e : stamp m m (n-a) = X)
    (many : w.M*q ≤ width m n)
    (near : n ≤ 100*(m+1)*w.s.N i)
    (p : Fin m) (good : w.s.N i+12*w.s.U i ≤ n-a ∨ Free X p) :
    Family w.A m n q a := by
  have le := (w.s.card_start win small).1
  have tw : width m n ≤ w.s.V i := w.s.local_width near
  have u := w.s.ueq i
  have ud := w.s.un i
  have v := w.s.vpos i
  have ns := win.1
  apply w.arm_count (t := 0) win ha ts le hx e p (w.s.V i) (w.wide_dense i) many
  · intro j _ x l r _
    have ux := Nat.mul_le_mul_left m r
    rw [Nat.mul_add] at ux
    have tw' := Nat.mul_le_mul_left m tw
    have := w.s.geq i
    have := w.s.gd i
    have := w.s.dn i
    exact ⟨l.le,by omega,.inr (.inl (by omega))⟩
  · intro k _ r _
    have b := r.trans ((Nat.mul_le_mul_right _ (show m-1 ≤ m by omega)).trans
      (Nat.mul_le_mul_left m (Nat.add_le_add_left tw (w.s.V i))))
    rw [Nat.mul_add] at b
    refine ⟨by omega,by omega,by omega,?_⟩
    rcases good with h|h
    · exact .inr (.inr (.inl (by omega)))
    · exact .inl h

end World

end
end RichBasis.Rising

/-!
# Count with the pivot in the low or striped region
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

variable {n i a q M p : ℕ} {u : Key m} {X : Label m} {t r : ℝ}

theorem tsum (hr : 0 < r) :
    ((m-1:ℕ):ℝ)*slit m r ≤ r/100 :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (slit_pos hr _).le).trans
    (slit_mul hr.le m)

theorem pattern_count (win : w.s.Window i n) (ha : a ∈ w.A) (ts : tag m a = post u)
    (le : a ≤ n) (hx : Core X) (e : stamp m m (n-a) = X)
    (box : Balance m n (n-a) p) (size : p + m*width m n ≤ w.s.N i + 20*w.s.U i)
    (hr : 0 < r) (ru : r ≤ 1) (d : Dense m M (w.θ i) (slit m r))
    (many : M*q ≤ width m n) (mode : (t = 0 ∧ r ≤ w.P.radius i) ∨ t = hub m)
    (pivot : ∀ k ≤ n-a, m*(n-a-k)+m*p ≤ p+m*(n-a) →
      Near (turn m) (wave (w.θ i) k) ((m-1:ℕ)*t) ((m-1:ℕ)*slit m r) →
      w.OpenAt i w.pivot (n-a-k)) :
    Family w.A m n q a := by
  apply w.arm_count (t := t) win ha ts le hx e w.pivot (p/m) d many
  · intro j ne x l u angle
    obtain ⟨a1,b1,c1⟩ := box.free l u
    refine ⟨w.s.box_lower win a1,b1,.inr (.inr (.inr ⟨c1.trans size,?_⟩))⟩
    unfold Pattern
    rw [coord,if_neg ne,sub_zero,radiusAt,if_neg ne]
    rcases mode with ⟨rfl,k⟩|rfl
    · exact .inl (angle.mono (div_le_div_of_nonneg_right k (by positivity)))
    · exact .inr (angle.mono (slit_small _ _ hr ru))
  · intro k l u angle
    obtain ⟨a1,b1,c1,d1⟩ := box.pivot l u
    exact ⟨a1,w.s.box_lower win b1,c1,.inr (pivot k a1 d1 angle)⟩

theorem mixed_count (win : w.s.Window i n) (ha : a ∈ w.A) (ts : tag m a = post u)
    (small : a ≤ 2*w.s.V i) (hx : Core X) (e : stamp m m (n-a) = X)
    (many : w.M*q ≤ width m n)
    (near : n ≤ 100*(m+1)*w.s.N i)
    (lo : w.s.N i ≤ n-a+200*(m*w.s.U i)) (hi : n-a+110*w.s.U i ≤ w.s.N i) :
    Family w.A m n q a := by
  have b := w.s.mixed_box win small lo (by omega)
  have v : m*width m n ≤ m*w.s.V i := Nat.mul_le_mul_left m (w.s.local_width near)
  have vu := w.s.ueq i
  apply w.pattern_count (t := hub m) win ha ts (w.s.card_start win small).1 hx e b
    (by omega) (wide_pos m) (by linarith [wide_le m]) (w.wide_dense i) many (.inr rfl)
  intro k _ d _
  have g := Nat.mul_le_mul_left m hi
  rw [Nat.mul_add,Nat.mul_left_comm m 110] at g
  exact .inl (by omega)

theorem stripe_count (win : w.s.Window i n) (ha : a ∈ w.A) (ts : tag m a = post u)
    (small : a ≤ 2*w.s.V i) (hx : Core X) (e : stamp m m (n-a) = X)
    (hr : 0 < r) (ru : r ≤ 1) (d : Dense m M (w.θ i) (slit m r))
    (many : M*q ≤ width m n) (near : n ≤ 100*(m+1)*w.s.N i)
    (hi : n-a ≤ w.s.N i+13*w.s.U i)
    (case' : (r ≤ w.P.radius i ∧ Near (turn m) (w.phase i (n-a)) 0 (9*w.P.radius i/10)) ∨
      Near (turn m) (w.phase i (n-a)) (peak m) (1/2)) :
    Family w.A m n q a := by
  have b := w.s.self_box win small
  have v : m*width m n ≤ m*w.s.V i := Nat.mul_le_mul_left m (w.s.local_width near)
  have vu := w.s.ueq i
  have le := (w.s.card_start win small).1
  have s : n-a+m*width m n ≤ w.s.N i+20*w.s.U i := by omega
  have t := tsum (m := m) hr
  rcases case' with ⟨bound,angle⟩|angle
  · apply w.pattern_count (t := 0) win ha ts le hx e b s hr ru d many (.inl ⟨rfl,bound⟩)
    intro k kl up ph
    refine .inr (.inr ⟨by omega,.inl ?_⟩)
    rw [coord,if_pos rfl,radiusAt,if_pos rfl]
    change Near _ (w.phase i (n-a-k)) _ _
    rw [w.phase_sub i kl]
    rw [mul_zero] at ph
    have g := angle.sub ph
    rw [sub_zero] at g
    exact g.mono (by linarith [w.P.radius_pos i])
  · apply w.pattern_count (t := hub m) win ha ts le hx e b s hr ru d many (.inr rfl)
    intro k kl up ph
    refine .inr (.inr ⟨by omega,.inr ?_⟩)
    rw [coord,if_pos rfl]
    change Near _ (w.phase i (n-a-k)) _ _
    rw [w.phase_sub i kl]
    have g := angle.sub ph
    have h := w.P.hm
    have eq : peak m - ((m-1:ℕ):ℝ)*hub m = hub m := by
      rw [peak,Nat.cast_sub (by omega),Nat.cast_one]
      ring
    rw [eq] at g
    exact g.mono (by linarith)

end World

end
end RichBasis.Rising

/-!
# Counting with a complete packet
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

variable {n a i k q : ℕ} {u : Key m}

def PacketFree (i : ℕ) (u : Key m) (a n : ℕ) : Prop :=
  w.s.D i + w.bias i u < a ∧ a ≤ w.s.D i + w.bias i u + width m n ∧
  Near (turn m) (wave (w.θ i) a) 0 (slit m 1)

theorem packet_free {l : Fin (m+1)} (t : width m n ≤ w.s.V i) (hu : ¬High u)
    (ne : l ≠ 0) (e : tag m a = strip (u,l)) (h : w.PacketFree i u a n) : a ∈ w.A := by
  have lo := h.1
  refine Layout.put_zone hu (by omega) e ⟨i,?_⟩
  rw [ZoneAt,if_neg ne]
  exact ⟨lo.le,h.2.1.trans (Nat.add_le_add_left t _),h.2.2⟩

theorem packet_range (t : width m n ≤ w.s.V i)
    (lo : w.s.N i ≤ n+110*w.s.U i) (hi : n ≤ w.s.N i+13*w.s.U i)
    (al : w.PacketFree i u a n)
    (kl : (m-1)*(w.s.D i+w.bias i u+1) ≤ k)
    (kh : k ≤ (m-1)*(w.s.D i+w.bias i u+width m n)) :
    a+k < n ∧ w.s.D i ≤ (n-a-k)+m*w.bias i u+113*w.s.U i ∧
    (n-a-k)+m*w.bias i u ≤ w.s.D i+14*w.s.U i := by
  have hm := w.P.hm
  have p := w.s.upos i
  have r := al.1
  have q := al.2.1
  have t' : m*width m n ≤ m*w.s.V i := Nat.mul_le_mul_left _ t
  have low : m*(w.s.D i+w.bias i u) ≤ a+k := by
    have e := (Nat.mul_le_mul_left (m-1) (Nat.le_succ (w.s.D i+w.bias i u))).trans kl
    have f := Nat.succ_mul (m-1) (w.s.D i+w.bias i u)
    rw [show (m-1).succ = m by omega] at f
    omega
  have high : a+k ≤ m*(w.s.D i+w.bias i u+width m n) := by
    have f := Nat.succ_mul (m-1) (w.s.D i+w.bias i u+width m n)
    rw [show (m-1).succ = m by omega] at f
    omega
  rw [Nat.mul_add] at low
  rw [Nat.mul_add,Nat.mul_add] at high
  have := Nat.mul_le_mul_left m (w.bias_bound i u)
  have := w.s.ueq i
  have := w.s.deq i
  have := w.s.ug i
  have := w.s.neq i
  omega

theorem packet_finish (t : width m n ≤ w.s.V i)
    (lo : w.s.N i ≤ n+110*w.s.U i) (hi : n ≤ w.s.N i+13*w.s.U i)
    (al : w.PacketFree i u a n)
    (kl : (m-1)*(w.s.D i+w.bias i u+1) ≤ k)
    (kh : k ≤ (m-1)*(w.s.D i+w.bias i u+width m n))
    (kp : Near (turn m) (wave (w.θ i) k) 0 ((m-1:ℕ)*slit m 1))
    (out : ¬ Near (turn m) (w.phase i (n-anchor u)) (peak m) (2/5)) :
    a+k < n ∧ w.ZoneAt i u 0 (n-a-k) := by
  obtain ⟨fk,low,high⟩ := w.packet_range t lo hi al kl kh
  refine ⟨fk,?_⟩
  rw [ZoneAt,if_pos rfl]
  refine ⟨low,high,fun e => out ?_⟩
  have l : anchor u ≤ n := by
    have := anchor_spec u
    have := w.s.large i
    have := w.s.vu i
    have := w.s.un i
    omega
  have s := e.add (al.2.2.add kp)
  have eq : w.phase i (n-a-k)-wave (w.θ i) (anchor u) +
      (wave (w.θ i) a + wave (w.θ i) k) = w.phase i (n-anchor u) := by
    rw [w.phase_sub i (by omega : k ≤ n-a),w.phase_sub i (by omega : a ≤ n),w.phase_sub i l]
    ring
  rw [eq,zero_add,add_zero] at s
  have bound := tsum (m := m) (r := 1) (by norm_num)
  exact s.mono (by linarith [slit_le (show (0:ℝ) ≤ 1 by norm_num) m])

theorem packet_family (hu : ¬High u) (e : stamp m (m+1) n = red m+post u)
    (near : n ≤ 100*(m+1)*w.s.N i) (lo : w.s.N i ≤ n+110*w.s.U i)
    (hi : n ≤ w.s.N i+13*w.s.U i)
    (out : ¬ Near (turn m) (w.phase i (n-anchor u)) (peak m) (2/5))
    (many : w.M*q ≤ width m n) (ta : tag m a = strip (u,Fin.last m))
    (al : w.PacketFree i u a n) : Family w.A m n q a := by
  have t : width m n ≤ w.s.V i := w.s.local_width near
  have hm := w.P.hm
  let r := fun j : Fin m => strip (u,j.castSucc)
  let p : Fin m := ⟨0,by omega⟩
  have ne : Fin.last m ≠ 0 := by
    intro g
    have : m = 0 := congrArg Fin.val g
    omega
  have le : a ≤ n := by
    have := al.2.1
    have := w.bias_bound i u
    have := w.s.gd i
    have := w.s.ug i
    have := w.s.vu i
    have h : 2*w.s.D i ≤ w.s.N i := Nat.mul_le_mul_right _ (by omega : 2 ≤ m+1)
    omega
  have inj : Function.Injective r := by
    intro j k eq
    have h : (u,j.castSucc) = (u,k.castSucc) := strip_inj hm eq
    exact Fin.ext (congrArg (fun x : Bit m => x.2.val) h)
  have sep (j : Fin m) : r j ≠ tag m a := by
    rw [ta]
    intro h
    have hh : (u,j.castSucc) = (u,Fin.last m) := strip_inj hm h
    have t : j.val = m := congrArg (fun x : Bit m => x.2.val) hh
    omega
  have total : ∑ j, r j = stamp m m (n-a) := by
    rw [stamp_sub m m le,e,ta,← packet_sum hm,Fin.sum_univ_castSucc]
    exact (add_sub_cancel_right _ _).symm
  have d : Dense m w.M (w.θ i) (slit m 1) :=
    (w.wide_dense i).mono (div_le_div_of_nonneg_right
      (by linarith [wide_le m]) (by positivity))
  apply count_slots (b := w.s.D i+w.bias i u) (t₀ := 0) hm r p
    (w.packet_free t hu ne ta al) le inj sep total d many
  · intro j hj x l v g h
    have b : j.castSucc ≠ 0 := by
      intro eq
      have h : j.val = 0 := congrArg Fin.val eq
      exact hj (Fin.ext h)
    exact w.packet_free t hu b g ⟨l,v,h⟩
  · intro k kl kh kp
    rw [mul_zero] at kp
    obtain ⟨a',g⟩ := w.packet_finish t lo hi al kl kh kp out
    exact ⟨by omega,fun he => Layout.put_zone hu (by omega) (l := 0) he ⟨i,g⟩⟩

end World

end
end RichBasis.Rising
