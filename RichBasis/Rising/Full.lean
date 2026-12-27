import RichBasis.Rising.Active

/-!
# Forcing entire blocks and many simultaneous replacements by subsets
-/

namespace RichBasis.Rising

open Finset Filter Powers
open Wide hiding World Layout Plan Block
open Wide.Size
open scoped Classical
noncomputable section
variable {m : ℕ}

open Design

namespace Site
variable (w : Site m)
variable {i j k v : ℕ}

variable {B : Set ℕ} {J : ℕ} {r : w.P.Route}

def missed (B : Set ℕ) (r : w.P.Route) :=
  (range (cap m (w.P.source r))).filter (fun v => w.row r v ∉ B)

theorem miss_bound (s : ∀ i ≥ J, w.world.Seen B i)
    (hr : w.P.enabled r) (h : J ≤ w.P.source r) :
    #(w.missed B r) ≤ w.P.source r := by
  by_contra! bad
  obtain ⟨F,sub,f⟩ := exists_subset_card_eq (show w.P.source r+1 ≤ #(w.missed B r) from bad)
  have q : Batch m (w.P.source r) F :=
    ⟨sub.trans (filter_subset _ _),f⟩
  obtain ⟨v,a,b⟩ := w.all_late (a := (r,F)) s ⟨hr,q⟩ h
  exact (mem_filter.mp (sub a)).2 b

theorem miss_out {v : ℕ} (h : v < cap m (w.P.source r))
    (f : v ∉ w.missed B r) : w.row r v ∈ B :=
  by_contra fun b => f (mem_filter.mpr ⟨mem_range.mpr h,b⟩)

theorem has_pin (s : ∀ i ≥ J, w.world.Seen B i) (h : J < j) :
    ∃ v, tipOK m (j,v) ∧ w.tip (j,v) ∈ B := by
  let r : w.P.Route := .inr (.inl j)
  have hp : 0 < j := by omega
  have t : #(w.missed B r) ≤ j := w.miss_bound (r := r) s hp h.le
  have k : ¬ range (cap m j) ⊆ w.missed B r := by
    intro b
    have q := card_le_card b
    rw [card_range] at q
    have := (cap_big m j).1
    omega
  obtain ⟨v,a,b⟩ := not_subset.mp k
  have l := mem_range.mp a
  exact ⟨v,⟨hp,l⟩,w.miss_out l b⟩

theorem full (s : ∀ i ≥ J, w.world.Seen B i) (h : J ≤ j) {g : w.P.Group}
    (hg : High (w.P.groupKey g)) :
    ∃ v < cap m j, ∀ k ≤ j, w.val (w.P.batch j g k) v ∈ B := by
  let r := fun k => (Sum.inl (w.P.batch j g k) : w.P.Route)
  let bad := fun k => w.missed B (r k)
  have t : ∀ k ∈ range (j+1), #(bad k) ≤ j := by
    intro k hk
    have l : k ≤ j := Nat.le_of_lt_succ (mem_range.mp hk)
    exact w.miss_bound (r := r k) s (w.P.batch_test hg l) h
  let D := (range (j+1)).biUnion bad
  have a : #D ≤ (j+1)*j := by
    simpa only [card_range] using card_biUnion_le_card_mul (range (j+1)) bad j t
  have b : ¬range (cap m j) ⊆ D := by
    intro f
    have l := (card_le_card f).trans a
    rw [card_range,mul_comm] at l
    exact (not_lt_of_ge l) (cap_big m j).2.1
  obtain ⟨v,hv,hb⟩ := not_subset.mp b
  have l := mem_range.mp hv
  refine ⟨v,l,fun k hk => w.miss_out (r := r k) l ?_⟩
  exact fun f => hb (mem_biUnion.mpr ⟨k,mem_range.mpr (Nat.lt_succ_of_le hk),f⟩)

theorem together (s : ∀ i ≥ J, w.world.Seen B i)
    {r t : w.P.Route} (hr : w.P.enabled r) (ht : w.P.enabled t)
    (ar : w.P.source r = j) (at' : w.P.source t = j) (h : J ≤ j) :
    ∃ F : Finset ℕ, 2*(m+1) < #F ∧ ∀ v ∈ F,
      v < cap m j ∧ w.row r v ∈ B ∧ w.row t v ∈ B := by
  let D := w.missed B r ∪ w.missed B t
  have a := w.miss_bound s hr (by rwa [ar])
  have b := w.miss_bound s ht (by rwa [at'])
  rw [ar] at a
  rw [at'] at b
  have small : #D ≤ 2*j := (card_union_le _ _).trans (by omega)
  refine ⟨range (cap m j) \ D,?_,?_⟩
  · have f := card_sdiff_add_card (range (cap m j)) D
    have g : #(range (cap m j)) ≤ #(range (cap m j) ∪ D) := card_le_card subset_union_left
    rw [card_range] at g
    have := (cap_big m j).2.2
    omega
  · intro v hv
    obtain ⟨l,q⟩ := mem_sdiff.mp hv
    have e := mem_range.mp l
    have z := not_or.mp (mt mem_union.mpr q)
    exact ⟨e,w.miss_out (by rwa [ar]) z.1,w.miss_out (by rwa [at']) z.2⟩

end Site

end
end RichBasis.Rising
