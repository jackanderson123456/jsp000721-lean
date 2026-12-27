import RichBasis.Linear.Core

/-!
# Finite checks for the two congruences

The first table checks triples with at least one term of label 0,
putting that term first and allowing unrestricted total colour.
The second table checks the remaining triples. Both are verified by
kernel reduction over small lists.
-/

namespace RichBasis.Linear

abbrev Has (t i j k : ℕ) := i = t ∨ j = t ∨ k = t

/-- A controller need only work at some colours. These are the colours
of the *pair*, before the controller is added. -/
def firstBad (w : ℕ) : List ℕ :=
  if w = 0 then [0,3,5,9,10] else if w = 1 then [0,8,12,6] else
  if w = 12 then [10,4,12,7] else [0,1,4,7,10]

def secondBad (w : ℕ) : List ℕ :=
  if w = 0 then [0,4,6,7] else if w = 1 then [1,4,7,10,11] else
  if w = 12 then [0,3,5,6] else [8,9,3,6]

def left (w : ℕ) := if w = 0 then 3 else if w = 1 then 3 else if w = 12 then 9 else 10
def right (w : ℕ) := if w = 0 then 9 else if w = 1 then 10 else 15

def guarded : List ℕ := [0,1,12,13]

abbrev Rules (r b i j k : ℕ) : Prop :=
  (r = 3 → Has 3 i j k ∨ (b ∈ firstBad 0 ∧ (b = 0 → i = 1 ∧ j = 1 ∧ k = 1))) ∧
  (r = 9 → Has 9 i j k ∨ (b+7)%13 ∈ secondBad 0) ∧
  (r = 4 → Has 3 i j k ∨ b ∈ firstBad 1) ∧
  (r = 11 → Has 10 i j k ∨ (b+4)%13 ∈ secondBad 1) ∧
  (r = 21 → Has 9 i j k ∨ (b+7)%13 ∈ firstBad 12) ∧
  (r = 27 → Has 15 i j k ∨ b ∈ secondBad 12) ∧
  (r = 23 → Has 10 i j k ∨ (b+4)%13 ∈ firstBad 13) ∧
  (r = 28 → Has 15 i j k ∨ b ∈ secondBad 13) ∧
  (r = 5 → b = 10 → Has 5 i j k) ∧
  (r ∈ special → b = colour r → ¬ Has 5 i j k) ∧
  (b = 1 → (r = 4 → Has 1 i j k ∧ Has 3 i j k) ∧
    (r = 21 → Has 12 i j k ∧ Has 9 i j k) ∧
    (r = 23 → Has 13 i j k ∧ Has 10 i j k) ∧
    (r = 27 → Has 15 i j k) ∧ (r = 7 → Has 7 i j k))

set_option synthInstance.maxSize 4096 in
instance (r b i j k : ℕ) : Decidable (Rules r b i j k) := by
  unfold Rules Has
  infer_instance

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 6000 in
theorem zero_table : ∀ i ∈ labels, ∀ j ∈ labels, ∀ b ∈ List.range 13,
    Rules ((0+i+j)%29) b 0 i j := by decide +kernel

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 6000 in
theorem sparse_table : ∀ i ∈ sparse, ∀ j ∈ sparse, ∀ k ∈ sparse,
    Rules ((i+j+k)%29) ((colour i+colour j+colour k)%13) i j k := by decide +kernel

theorem outside_one_side : ∀ w ∈ wings, ∀ b ∈ List.range 13,
    b ∉ firstBad w ∨ b ∉ secondBad w := by decide

theorem outside_zero : ∀ b ∈ List.range 13,
    b ∉ firstBad 0 ∨ b ∉ secondBad 0 ∨ b = 0 := by decide

theorem safe_pair : ∀ i ∈ labels, ∀ j ∈ labels,
    ((i+j)%29 = 0 → i = 0 ∧ j = 0) ∧
    ((i+j)%29 ∈ guarded → i = 5 → j = 7) ∧
    ((i+j)%29 ∈ guarded → j = 5 → i = 7) := by decide

theorem routing : ∀ r ∈ List.range 29, r = 0 ∨ r = 5 ∨ r ∈ special ∨
    ∃ w ∈ wings, ∃ t ∈ labels, w+t = r := by decide

end RichBasis.Linear
