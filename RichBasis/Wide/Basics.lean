import RichBasis.Powers.Pruning
import RichBasis.Powers.Choices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# High keys and two families of translations

The marker moduli and the pin marker have been enlarged in Powers.Digits
and Powers.Labels. This leaves the earlier construction intact. Here we
use a packet only for keys with second marker 0, 1, or 2.
-/

namespace RichBasis.Wide

open Finset Filter Powers
noncomputable section
variable {m : ℕ}

def level (u : Key m) : ℕ := u.1.2.val
def High (u : Key m) : Prop := 3 ≤ level u
def side (u : Key m) : Bool := decide (level u = 2)

@[simp] theorem pin_level (m : ℕ) : level (pinKey m) = 3 :=
  ZMod.val_natCast_of_lt (n := 4*m+9) (a := 3) (by omega)

@[simp] theorem pin_high (m : ℕ) : High (pinKey m) := (pin_level m).ge
@[simp] theorem pad_level (m : ℕ) : level (padKey m) = 0 := ZMod.val_zero
@[simp] theorem pad_low (m : ℕ) : ¬High (padKey m) := by simp [High]

def scout (b : Bool) (c : Fin m → Color m) (r : Fin (m+1)) : Key m :=
  (((r.val+2:ℕ),((if b then 2 else 1 : ℕ) : ZMod (4*m+9))),c)

theorem scout_level (b : Bool) (c : Fin m → Color m) (r : Fin (m+1)) :
    level (scout b c r) = if b then 2 else 1 :=
  ZMod.val_natCast_of_lt (by split <;> omega)

@[simp] theorem scout_side (b : Bool) (c : Fin m → Color m) (r : Fin (m+1)) :
    side (scout b c r) = b := by cases b <;> simp [side,scout_level]

theorem scout_low (b : Bool) (c : Fin m → Color m) (r : Fin (m+1)) :
    ¬High (scout b c r) := by unfold High; rw [scout_level]; split <;> omega

theorem scout_alone (b : Bool) (c : Fin m → Color m) (r : Fin (m+1)) :
    Alone (scout b c r) := by
  refine ⟨(guard_first c r).1,fun e => ?_⟩
  have h := scout_level b c r
  rw [level,e,ZMod.val_zero] at h
  split at h <;> omega

theorem scout_inj (b : Bool) (c : Fin m → Color m) : Function.Injective (scout b c) := by
  intro i j e
  have a := congrArg (fun u : Key m => u.1.1) e
  exact guard_inj c (Prod.ext (Prod.ext a rfl) rfl)

theorem high_neq_pad {u : Key m} (h : High u) : u ≠ padKey m :=
  fun e => pad_low m (e ▸ h)

theorem low_neq_pin {u : Key m} (h : ¬High u) : u ≠ pinKey m :=
  fun e => h (e.symm ▸ pin_high m)

theorem strip_low {u : Key m} (h : ¬High u) (l : Fin (m+1)) :
    ¬High (grid (.inr (u,l))) := by
  unfold High level at *
  by_cases e : l.val = 1 <;> simp [grid,e]
  omega

/-- A description of the summands independent of the choice of scales. -/
structure Layout (m : ℕ) where
  K : ℕ
  d : ℕ
  heavy : Key m → ℕ → Prop
  stripe : Fin m → ℕ → Prop
  zone : Bit m → ℕ → Prop

def Block (d k x : ℕ) (B : Set ℕ) : Prop := ∀ j < k, x + d*j ∈ B

namespace Layout

variable {T : Layout m} {x n : ℕ} {B : Set ℕ} {D : Prop}

def place (T : Layout m) : Row m → ℕ → Prop
  | .inl j, x => (tag m x).2.1 j = rho j → (tag m x).2.2 j = 0 → T.stripe j x
  | .inr (.inl u), x =>
      (High u → T.heavy u x) ∧
      (¬High u → (∃ j < T.K, x = anchor u + T.d*j) ∨ (u = padKey m ∧ x = 0))
  | .inr (.inr b), x => ¬ High b.1 ∧ T.zone b x

structure Hit (T : Layout m) (w : Row m) (x : ℕ) : Prop where
  shape : Shape w (tag m x)
  loc : T.place w x

def set (T : Layout m) : Set ℕ := {x | 0 < x ∧ ∃ w, T.Hit w x}
def In (T : Layout m) (B : Set ℕ) : Prop := ∀ x ∈ B, ∃ w, T.Hit w x

theorem positive (T : Layout m) : 0 ∉ T.set := fun e => lt_irrefl _ e.1

theorem in_set (s : B ⊆ T.set) : T.In B := fun _ h => (s h).2

theorem in_pad (s : B ⊆ T.set) : T.In (insert 0 B) := by
  rintro x (rfl|h)
  · exact ⟨.inr (.inl (padKey m)),⟨⟨trivial,tag_zero _⟩,fun h => (pad_low m h).elim,
      fun _ => .inr ⟨rfl,rfl⟩⟩⟩
  · exact (s h).2

theorem rows {k : ℕ} (hb : T.In B) (h : Has D B k n) :
    ∃ f : Fin k → ℕ, ∃ w : Fin k → Row m, Gives D B univ f n ∧
      (∀ i, T.Hit (w i) (f i)) ∧ Fits univ w (fun i => tag m (f i)) ∧
      ∑ i, tag m (f i) = stamp m k n := by
  obtain ⟨f,hf⟩ := h
  choose w hw using fun i => hb (f i) (hf.1 i (mem_univ _))
  refine ⟨f,w,hf,hw,fun i _ => (hw i).shape,?_⟩
  rw [hf.read,card_univ,Fintype.card_fin]

theorem pin_row_of_tag (hm : 2 ≤ m) {w : Row m} (e : Shape w (tag m x))
    (hp : tag m x = post (pinKey m)) : w = needle m := by
  rw [hp] at e
  rcases w with j|s
  · exact (arm_not_special hm e (.inl (pinKey m)) rfl).elim
  · have eq : red m + label s = red m + post (pinKey m) := by rw [← e.2]
    have f := private_key (core_red m) (clean_private (clean_red m) _) (core_red m) eq
    exact congrArg Sum.inr (get_anchor (alone_pin m) f)

theorem scout_value {c : Fin m → Color m} {b : Bool} {r : Fin (m+1)}
    (h : T.Hit (.inr (.inl (scout b c r))) x) :
    ∃ j < T.K, x = anchor (scout b c r) + T.d*j :=
  (h.loc.2 (scout_low _ _ _)).resolve_right fun e =>
    (scout_alone b c r).1 (congrArg (fun u : Key m => u.1.1) e.1)

theorem put_heavy {u : Key m} (hu : High u) (hp : 0 < x) (he : tag m x = post u)
    (hx : T.heavy u x) : x ∈ T.set :=
  ⟨hp,.inr (.inl u),⟨⟨trivial,he⟩,fun _ => hx,fun a => (a hu).elim⟩⟩

theorem put_low {u : Key m} (hu : ¬High u) (hp : 0 < x) (he : tag m x = post u)
    {j : ℕ} (hj : j < T.K) (hx : x = anchor u + T.d*j) : x ∈ T.set :=
  ⟨hp,.inr (.inl u),⟨⟨trivial,he⟩,fun a => (hu a).elim,fun _ => .inl ⟨j,hj,hx⟩⟩⟩

theorem put_arm {j : Fin m} {z : Label m} (hz : Core z) (hp : 0 < x)
    (he : tag m x = axis z j) (ha : z.2.1 j = rho j → z.2.2 j = 0 → T.stripe j x) :
    x ∈ T.set := by
  refine ⟨hp,.inl j,⟨?_,?_⟩⟩
  · rw [he]
    exact axis_arm hz j
  · unfold place
    simpa [he,axis] using ha

theorem put_zone {u : Key m} (hu : ¬High u) {l : Fin (m+1)} (hp : 0 < x)
    (he : tag m x = strip (u,l)) (h : T.zone (u,l) x) : x ∈ T.set :=
  ⟨hp,.inr (.inr (u,l)),⟨⟨low_neq_pin hu,he⟩,hu,h⟩⟩

end Layout

end
end RichBasis.Wide
