import RichBasis.Powers.Full
import RichBasis.Powers.Scales

/-!
# The set of positive integers

The shift by the padding anchor means that zero, used only to
complete a short representation, is never a pin or a guard.
-/

namespace RichBasis.Powers

open Finset
noncomputable section
variable {m : ℕ}
variable {x i j : ℕ}

def stamp (m k n : ℕ) := code m n + k • post (padKey m)
abbrev tag (m n : ℕ) := stamp m 1 n

@[simp] theorem tag_zero (m : ℕ) : tag m 0 = post (padKey m) := by
  simp [tag,stamp]

theorem stamp_add (m k l a b : ℕ) :
    stamp m (k+l) (a+b) = stamp m k a + stamp m l b := by
  rw [stamp,stamp,stamp,code_add,add_smul]
  abel

theorem stamp_sub (m k : ℕ) {y n : ℕ} (h : y ≤ n) :
    stamp m k (n-y) = stamp m (k+1) n - tag m y := by
  rw [eq_sub_iff_add_eq,← stamp_add,Nat.sub_add_cancel h]

theorem tag_sum {ι : Type} (m : ℕ) (I : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ I, tag m (f i) = stamp m #I (∑ i ∈ I, f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [stamp]
  | @insert a I ha ih =>
    rw [sum_insert ha,sum_insert ha,ih,card_insert_of_notMem ha,add_comm (f a),stamp_add,add_comm]

def lift (z : Label m) : ℕ :=
  (small_lift (z - post (padKey m))).choose

theorem lift_spec (z : Label m) : 0 < lift z ∧ lift z ≤ period m ∧ tag m (lift z) = z := by
  obtain ⟨hp,hu,he⟩ := (small_lift (z - post (padKey m))).choose_spec
  exact ⟨hp,hu,by rw [tag,stamp,one_smul,lift,he,sub_add_cancel]⟩

def point (z : Label m) (b t : ℕ) := b + lift (z - code m b) + period m * t

theorem point_tag (z : Label m) (b t : ℕ) : tag m (point z b t) = z := by
  have e := (lift_spec (z - code m b)).2.2
  unfold tag stamp at e ⊢
  rw [point,code_add,code_mul_period,add_zero,code_add,add_assoc,e,add_sub_cancel]

theorem point_range (z : Label m) (b : ℕ) (t : Fin (quota m i)) :
    b < point z b t.val ∧ point z b t.val ≤ b + tick m i := by
  obtain ⟨hp,hu,_⟩ := lift_spec (z - code m b)
  have h : period m * (t.val+1) ≤ tick m i := Nat.mul_le_mul_left _ t.isLt
  rw [Nat.mul_succ] at h
  unfold point
  omega

theorem point_inj (z : Label m) (b : ℕ) : Function.Injective (point z b) := by
  intro v w e
  exact Nat.eq_of_mul_eq_mul_left (period_pos m) (Nat.add_left_cancel e)

def anchor (u : Key m) := lift (post u)
def pin (m i : ℕ) := point (post (pinKey m)) (40*scale m i) 0
def test (m i : ℕ) := point (red m + post (pinKey m) - m • post (padKey m)) (center m i) 0

theorem pin_tag (m i : ℕ) : tag m (pin m i) = post (pinKey m) := point_tag _ _ _

theorem test_stamp (m i : ℕ) :
    stamp m (m+1) (test m i) = red m + post (pinKey m) := by
  have e : tag m (test m i) = red m + post (pinKey m) - m • post (padKey m) := point_tag _ _ _
  rw [stamp,add_smul,add_comm (m • _),← add_assoc]
  change tag m (test m i) + m • post (padKey m) = _
  rw [e,sub_add_cancel]

theorem point_first (z : Label m) (b : ℕ) : b < point z b 0 ∧ point z b 0 ≤ b + period m := by
  obtain ⟨hp,hu,_⟩ := lift_spec (z - code m b)
  unfold point
  rw [Nat.mul_zero]
  omega

theorem pin_bounds (m i : ℕ) :
    40*scale m i < pin m i ∧ pin m i ≤ 41*scale m i := by
  unfold pin
  have := point_first (post (pinKey m)) (40*scale m i)
  have := period_tick m i
  have := tick_slack m i
  have := slack_scale m i
  omega

theorem test_bounds (m i : ℕ) :
    center m i < test m i ∧ test m i ≤ center m i + period m := point_first _ _

theorem pin_before (m : ℕ) (h : i < j) : pin m i ≤ tick m j := by
  have := (pin_bounds m i).2
  have := scale_center m i
  have := tick_far m h
  omega

theorem pin_large (m i : ℕ) : i < pin m i := by
  have := scale_large m i
  have := (pin_bounds m i).1
  omega

theorem test_large (m i : ℕ) : i < test m i := by
  have := scale_large m i
  have := scale_center m i
  have := (test_bounds m i).1
  omega

theorem pin_strict (m : ℕ) : StrictMono (pin m) := by
  intro i j hij
  have := pin_before m hij
  have := tick_slack m j
  have := slack_scale m j
  have := (pin_bounds m j).1
  omega


def Location (w : Row m) (x : ℕ) : Prop :=
  match w with
  | .inl j => (tag m x).2.1 j = rho j → (tag m x).2.2 j = 0 → Safe m x
  | .inr (.inl u) =>
      (u = pinKey m → ∃ i, x = pin m i) ∧
      (u ≠ pinKey m → x = anchor u ∨ (u = padKey m ∧ x = 0))
  | .inr (.inr _) => Band m x

structure Entry (w : Row m) (x : ℕ) : Prop where
  shape : Shape w (tag m x)
  whereAt : Location w x

/-- Every actual summand is positive. -/
def A (m : ℕ) : Set ℕ := {x | 0 < x ∧ ∃ w : Row m, Entry w x}

theorem positive (m : ℕ) : 0 ∉ A m := fun e => lt_irrefl _ e.1

theorem pad_entry (m : ℕ) : Entry (.inr (.inl (padKey m))) 0 :=
  ⟨⟨trivial,tag_zero _⟩,⟨fun e => (pin_ne_pad m e.symm).elim,fun _ => .inr ⟨rfl,rfl⟩⟩⟩

theorem pin_entry (m i : ℕ) : Entry (needle m) (pin m i) :=
  ⟨⟨trivial,pin_tag _ _⟩,⟨fun _ => ⟨i,rfl⟩,fun h => (h rfl).elim⟩⟩

theorem pin_mem (m i : ℕ) : pin m i ∈ A m :=
  ⟨(Nat.zero_le i).trans_lt (pin_large m i),_,pin_entry _ _⟩

theorem anchor_spec (u : Key m) :
    0 < anchor u ∧ anchor u ≤ period m ∧ tag m (anchor u) = post u :=
  lift_spec _

theorem anchor_mem {u : Key m} (h : u ≠ pinKey m) : anchor u ∈ A m := by
  obtain ⟨hp,_,he⟩ := anchor_spec u
  refine ⟨hp, .inr (.inl u), ⟨⟨trivial,he⟩,?_⟩⟩
  exact ⟨fun e => (h e).elim,fun _ => .inl rfl⟩

theorem guard_value {c : Fin m → Color m} {r : Fin (m+1)}
    (h : Entry (.inr (.inl (guard c r))) x) : x = anchor (guard c r) :=
  (h.whereAt.2 (guard_ne_pin _ _)).resolve_right fun e => guard_ne_pad _ _ e.1

theorem pin_value (h : Entry (needle m) x) : ∃ i, x = pin m i :=
  h.whereAt.1 rfl

theorem pin_row (hm : 2 ≤ m) {w : Row m} (e : Entry w (pin m i)) : w = needle m := by
  have h := e.shape
  rw [pin_tag] at h
  rcases w with j|s
  · exact (arm_not_special hm h (.inl (pinKey m)) rfl).elim
  · have eq : red m + label s = red m + post (pinKey m) := by rw [← h.2]
    have f := private_key (core_red m) (clean_private (clean_red m) _) (core_red m) eq
    exact congrArg Sum.inr (get_anchor (alone_pin m) f)

theorem arm_mem {j : Fin m} {z : Label m} (hz : Core z) (hp : 0 < x)
    (he : tag m x = axis z j) (ha : z.2.1 j = rho j → z.2.2 j = 0 → Safe m x) :
    x ∈ A m := by
  refine ⟨hp,.inl j,⟨?_,?_⟩⟩
  · rw [he]
    exact axis_arm hz j
  · unfold Location
    simpa [he,axis] using ha

theorem band_mem {u : Key m} (hu : u ≠ pinKey m) {l : Fin (m+1)} (hp : 0 < x)
    (he : tag m x = strip (u,l)) (h : Band m x) : x ∈ A m :=
  ⟨hp,.inr (.inr (u,l)),⟨⟨hu,he⟩,h⟩⟩

end
end RichBasis.Powers
