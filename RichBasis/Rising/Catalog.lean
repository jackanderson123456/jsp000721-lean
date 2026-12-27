import RichBasis.Rising.Escape

/-!
# Catalogue of blocks, stocks and pairs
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

/-- One uniform capacity for groups, banks and stocks. -/
def cap (m j : ℕ) := (j+2)^2 + 2*(m+1) + 2

theorem cap_big (m j : ℕ) : j+1 ≤ cap m j ∧ j*(j+1) < cap m j ∧
    2*j + 2*(m+1) < cap m j := by
  unfold cap
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem cap_mono (m : ℕ) : Monotone (cap m) := by
  intro i j h
  unfold cap
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.pow_le_pow_left (Nat.add_le_add_right h 2) _) _) _

abbrev Group := Key m ⊕ Option (Fin P.nets.q)
abbrev Shelf := Option (Fin P.nets.n × Fin P.K)
abbrev Stem := P.Group ⊕ ((Key m × Bool) × Option P.Shelf)
abbrev Line := ℕ × P.Stem × ℕ
abbrev Cell := P.Line × ℕ
abbrev Tip := ℕ × ℕ
abbrev Route := P.Line ⊕ (ℕ ⊕ (Tip × P.Cell))
abbrev Task := P.Route × Finset ℕ

def groupKey (g : P.Group) : Key m := g.elim id (fun _ => pinKey m)

def owner (e : P.Stem) : Key m := e.elim P.groupKey (fun z => z.1.1)

def color (e : P.Stem) : Bool := e.elim (fun _ => false) (fun z => z.1.2)

def batch (j : ℕ) (g : P.Group) (k : ℕ) : P.Line := (j,.inl g,k)

def bank (j : ℕ) (u : Key m) (b : Bool) : P.Line := (j,.inr ((u,b),none),0)

def stock (j : ℕ) (u : Key m) (b : Bool) (l : P.Shelf) : P.Line :=
  (j,.inr ((u,b),some l),0)

def keyOf (d : P.Line) := P.owner d.2.1

/-- A block has j+1 offsets. All remaining lines consist of singletons. -/
def legal (d : P.Line) : Prop :=
  High (P.keyOf d) ∧ d.2.2 ≤ d.1 ∧ (∀ z, d.2.1 = .inr z → d.2.2 = 0)

def testable (d : P.Line) : Prop :=
  P.legal d ∧ ∀ z, d.2.1 = .inr z → z.2 = none ∧ z.1.1 ≠ pinKey m

def valid (q : P.Cell) : Prop := P.legal q.1 ∧ q.2 < cap m q.1.1

def ordinary (q : P.Cell) : Prop := P.valid q ∧ P.keyOf q.1 ≠ pinKey m

def tipOK (m : ℕ) (p : Tip) := 0 < p.1 ∧ p.2 < cap m p.1

def topAge (p : Tip) (q : P.Cell) := max p.1 q.1.1

def mate (p : Tip) (q : P.Cell) : P.Line :=
  P.bank (P.topAge p q-1) (P.keyOf q.1) (!P.color q.1.2.1)

def latest : P.Route → ℕ
  | .inl d => d.1
  | .inr (.inl j) => j
  | .inr (.inr (p,q)) => P.topAge p q

def source : P.Route → ℕ
  | .inl d => d.1
  | .inr (.inl j) => j
  | .inr (.inr (p,q)) => P.topAge p q-1

def who : P.Route → Key m
  | .inl d => P.keyOf d
  | .inr _ => pinKey m

def enabled : P.Route → Prop
  | .inl d => P.testable d
  | .inr (.inl j) => 0 < j
  | .inr (.inr (p,q)) => tipOK m p ∧ P.ordinary q

def Batch (m j : ℕ) (F : Finset ℕ) : Prop :=
  F ⊆ range (cap m j) ∧ #F = j+1

def allowed (a : P.Task) : Prop := P.enabled a.1 ∧ Batch m (P.source a.1) a.2

theorem source_le (d : P.Route) :
    P.source d ≤ P.latest d ∧ P.latest d ≤ P.source d + 1 := by
  rcases d with d | j | ⟨p,q⟩ <;> simp [source,latest]
  omega

theorem who_high {a : P.Task} (h : P.allowed a) : High (P.who a.1) := by
  rcases a with ⟨d|t,F⟩
  · exact h.1.1.1
  exact pin_high _

theorem batch_test {j k : ℕ} {g : P.Group} (hu : High (P.groupKey g)) (hk : k ≤ j) :
    P.testable (P.batch j g k) := by
  exact ⟨⟨hu,hk,fun _ h => by cases h⟩,fun _ h => by cases h⟩

theorem bank_test {u : Key m} (hu : High u) (ne : u ≠ pinKey m) (j : ℕ) (b : Bool) :
    P.testable (P.bank j u b) := by
  refine ⟨⟨hu,Nat.zero_le _,fun _ _ => rfl⟩,fun z hz => ?_⟩
  change Sum.inr ((u,b),none) = _ at hz
  rw [← Sum.inr.inj hz]
  exact ⟨rfl,ne⟩

theorem stock_ok {u : Key m} (hu : High u) (j : ℕ) (b : Bool) (l : P.Shelf) :
    P.legal (P.stock j u b l) := ⟨hu,Nat.zero_le _,fun _ _ => rfl⟩

theorem mate_test {p : Tip} {q : P.Cell} (h : P.ordinary q) :
    P.testable (P.mate p q) := P.bank_test h.1.1.1 h.2 _ _

theorem Batch.mem {m j : ℕ} {F : Finset ℕ} (h : Batch m j F) {v : ℕ} (a : v ∈ F) :
    v < cap m j := mem_range.mp (h.1 a)

def resources (j : ℕ) : Finset P.Task :=
  let I := range (j+1)
  let V := range (cap m j)
  let D : Finset P.Line := I ×ˢ (univ ×ˢ I)
  let C : Finset P.Cell := D ×ˢ V
  let T : Finset Tip := I ×ˢ V
  let paths : Finset P.Route :=
    D.disjSum (I.disjSum (T ×ˢ C))
  paths ×ˢ V.powerset

theorem resources_ok {a : P.Task} (h : P.allowed a) :
    a ∈ P.resources (P.latest a.1) := by
  rcases a with ⟨d,F⟩
  have b : Batch m (P.source d) F := h.2
  refine mem_product.mpr ⟨?_,mem_powerset.mpr (b.1.trans
    (range_mono (cap_mono m (P.source_le d).1)))⟩
  have c : P.enabled d := h.1
  rcases d with d | j | ⟨p,q⟩
  · have t : d.2.2 ≤ d.1 := c.1.2.1
    simp [latest, Nat.lt_succ_of_le t]
  · simp [latest]
  · obtain ⟨hp,hq⟩ := (show tipOK m p ∧ P.ordinary q from c)
    have l : p.1 ≤ P.topAge p q := le_max_left _ _
    have g : q.1.1 ≤ P.topAge p q := le_max_right _ _
    have r := hp.2.trans_le (cap_mono m l)
    have s := hq.1.2.trans_le (cap_mono m g)
    have e := hq.1.1.2.1.trans g
    simp [latest, Nat.lt_succ_of_le l, Nat.lt_succ_of_le g, Nat.lt_succ_of_le e, r,s]


end Design

end
end RichBasis.Rising
