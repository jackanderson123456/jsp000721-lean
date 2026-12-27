import RichBasis.Wide.Constants

/-!
# Layouts with infinitely many offsets
-/

namespace RichBasis.Rising

open Finset Filter Powers
open Wide hiding World Layout Plan Block
open Wide.Size
open scoped Classical
noncomputable section
variable {m : ℕ}

structure Layout (m : ℕ) where
  offset : ℕ → ℕ
  heavy : Key m → ℕ → Prop
  stripe : Fin m → ℕ → Prop
  zone : Bit m → ℕ → Prop


namespace Layout

variable {T : Layout m} {x n : ℕ} {B : Set ℕ} {D : Prop}

def place (T : Layout m) : Row m → ℕ → Prop
  | .inl j, x => (tag m x).2.1 j = rho j → (tag m x).2.2 j = 0 → T.stripe j x
  | .inr (.inl u), x =>
      (High u → T.heavy u x) ∧
      (¬High u → (∃ j, x = anchor u + T.offset j) ∨ (u = padKey m ∧ x = 0))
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
    ∃ j, x = anchor (scout b c r) + T.offset j :=
  (h.loc.2 (scout_low _ _ _)).resolve_right fun e =>
    (scout_alone b c r).1 (congrArg (fun u : Key m => u.1.1) e.1)

theorem put_heavy {u : Key m} (hu : High u) (hp : 0 < x) (he : tag m x = post u)
    (hx : T.heavy u x) : x ∈ T.set :=
  ⟨hp,.inr (.inl u),⟨⟨trivial,he⟩,fun _ => hx,fun a => (a hu).elim⟩⟩

theorem put_low {u : Key m} (hu : ¬High u) (hp : 0 < x) (he : tag m x = post u)
    {j : ℕ} (hx : x = anchor u + T.offset j) : x ∈ T.set :=
  ⟨hp,.inr (.inl u),⟨⟨trivial,he⟩,fun a => (hu a).elim,fun _ => .inl ⟨j,hx⟩⟩⟩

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
end RichBasis.Rising
