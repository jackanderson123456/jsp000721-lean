import RichBasis.Rising.Palette
import RichBasis.Wide.Lacunary

/-!
# Ordering the independent positions at all ages
-/

namespace RichBasis.Rising

open Finset Filter Powers
open Wide hiding World Layout Plan Block
open Wide.Size
open scoped Classical
noncomputable section
variable {m : ℕ}

namespace Design
variable (P : Design m)

/-- The common offset, a pin, or the base of a block or singleton. -/
abbrev Kind := Option (Option P.Stem)
abbrev Units (j : ℕ) := P.Kind × Fin (cap m j)
abbrev Slot := Σ j : ℕ, Option (P.Units j)

def start (j : ℕ) := ∑ t ∈ range j, (Fintype.card (P.Units t) + 1)
def stop (j : ℕ) := P.start j + Fintype.card (P.Units j)

theorem start_succ (j : ℕ) : P.start (j+1) = P.stop j + 1 := by
  unfold stop start
  rw [sum_range_succ]; omega

theorem start_mono : StrictMono P.start := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [P.start_succ,stop]; omega

theorem advances {i j : ℕ} (h : i < j) : P.stop i < P.start j := by
  have := P.start_mono.monotone (show i+1 ≤ j from h)
  rwa [P.start_succ] at this

theorem stop_mono : StrictMono P.stop :=
  fun _ _ h => (P.advances h).trans_le (Nat.le_add_right _ _)

def idx : P.Slot → ℕ
  | ⟨j,none⟩ => P.stop j
  | ⟨j,some z⟩ => P.start j + (Fintype.equivFin (P.Units j) z).val

theorem inside (j : ℕ) (z : P.Units j) :
    P.start j ≤ P.idx ⟨j,some z⟩ ∧ P.idx ⟨j,some z⟩ < P.stop j := by
  have := (Fintype.equivFin (P.Units j) z).isLt
  rw [idx,stop]; omega

theorem bounds (j : ℕ) (z : Option (P.Units j)) :
    P.start j ≤ P.idx ⟨j,z⟩ ∧ P.idx ⟨j,z⟩ ≤ P.stop j := by
  cases z with
  | none => exact ⟨Nat.le_add_right _ _,le_rfl⟩
  | some z => exact ⟨(P.inside j z).1,(P.inside j z).2.le⟩

theorem idx_inj : Function.Injective P.idx := by
  rintro ⟨i,u⟩ ⟨j,v⟩ e
  have a := P.bounds i u
  have b := P.bounds j v
  rcases lt_trichotomy i j with lt|eq|gt
  · have := P.advances lt; omega
  · subst j
    cases u with
    | none =>
      cases v with
      | none => rfl
      | some z => exact (ne_of_lt (P.inside _ z).2 e.symm).elim
    | some z =>
      cases v with
      | none => exact (ne_of_lt (P.inside _ z).2 e).elim
      | some y =>
        rw [idx,idx] at e
        have q := (Fintype.equivFin (P.Units i)).injective (Fin.ext (Nat.add_left_cancel e))
        rw [q]
  · have := P.advances gt; omega

def labelOf : P.Kind → Key m
  | none => padKey m
  | some none => pinKey m
  | some (some e) => P.owner e

def assigned (i j : ℕ) : P.Kind → ℕ → ℝ
  | none, _ => P.shine i j
  | some none, v => tone m (P.tipTone i (j,v))
  | some (some e), v => P.baseAngle i (j,e,v)

def required : P.Slot → Label m
  | ⟨_,none⟩ => post (padKey m)
  | ⟨_,some (e,_)⟩ => post (P.labelOf e)

def phase (i : ℕ) : P.Slot → ℝ
  | ⟨_,none⟩ => 0
  | ⟨j,some (e,v)⟩ => P.assigned i j e v.val

def place (j : ℕ) (e : P.Kind) (v : ℕ) : P.Slot :=
  ⟨j,some (e,⟨v % cap m j,Nat.mod_lt _ (by have := (cap_big m j).1; omega)⟩)⟩

theorem place_bounds (j : ℕ) (e : P.Kind) (v : ℕ) :
    P.start j ≤ P.idx (P.place j e v) ∧ P.idx (P.place j e v) < P.stop j :=
  P.inside _ _

theorem place_inj {j u v : ℕ} {e : P.Kind} (a : u < cap m j)
    (b : v < cap m j) (h : P.place j e u = P.place j e v) : u = v := by
  let f : P.Slot → ℕ := fun t => (t.2.map (fun z => z.2.val)).getD 0
  have hh := congrArg f h
  change u % cap m j = v % cap m j at hh
  rwa [Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b] at hh

theorem place_phase {j v : ℕ} (i : ℕ) (e : P.Kind) (a : v < cap m j) :
    P.phase i (P.place j e v) = P.assigned i j e v := by
  change P.assigned i j e (v % cap m j) = _
  rw [Nat.mod_eq_of_lt a]

structure Offsets (a b ε : ℝ) (R Z : ℕ) where
  val : P.Slot → ℕ
  label : ∀ s, tag m (val s) = P.required s
  pos : ∀ s, Z < val s
  sep : ∀ {s t : P.Slot}, P.idx s < P.idx t → R*val s < val t
  mono : ∀ {s t : P.Slot}, P.idx s < P.idx t → val s < val t
  θ : ℕ → ℝ
  slope : ∀ i, a ≤ θ i ∧ θ i ≤ b
  hit : ∀ i s, P.idx s ≤ P.stop i →
    Near (turn m) (wave (θ i) (val s)) (P.phase i s) ε

theorem offsets_exist {a b ε : ℝ} (ab : a < b) (pe : 0 < ε) (R Z : ℕ) :
    ∃ x : P.Offsets a b ε R Z, ∃ D : ℕ, 2 ≤ D ∧ ∀ j, x.val ⟨j,none⟩ ≤ D^(P.stop j+1) := by
  obtain ⟨t,D,d,upper⟩ := rapid_with_bound P.hm ab pe R Z
    (Function.extend P.idx P.required (fun _ => 0))
  choose θ lo hi hit using fun i =>
    t.realize (Function.extend P.idx (P.phase i) (fun _ => 0)) (P.stop i)
  refine ⟨⟨fun s => t.val (P.idx s),?_,fun _ => t.big _,fun h => t.gap _ _ h,
    fun h => t.inc h,θ,fun i => ⟨lo i,hi i⟩,?_⟩,D,d,fun j => upper (P.stop j)⟩
  · intro s
    rw [t.tag,P.idx_inj.extend_apply]
  · intro i s hs
    simpa only [P.idx_inj.extend_apply] using hit i (P.idx s) hs


end Design

end
end RichBasis.Rising
