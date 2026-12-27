import RichBasis.Problem

/-!
# A linear representation bound at order three

The coarse label of a summand is shifted by seven. The second
coordinate, called its colour, is unshifted. Zero is used only to
pad short representations in the proof about subbases.
-/

namespace RichBasis.Linear

open Filter

def tag (x : ℕ) := (x+7)%29
def pair (x : ℕ) := (x+14)%29
def tri (x : ℕ) := (x+21)%29
def col (x : ℕ) := x%13

theorem tag_lt (x : ℕ) : tag x < 29 := Nat.mod_lt _ (by decide)
theorem pair_lt (x : ℕ) : pair x < 29 := Nat.mod_lt _ (by decide)
theorem tri_lt (x : ℕ) : tri x < 29 := Nat.mod_lt _ (by decide)
theorem col_lt (x : ℕ) : col x < 13 := Nat.mod_lt _ (by decide)

theorem tag_add (x y : ℕ) : pair (x+y) = (tag x + tag y)%29 := by
  unfold pair tag
  rw [Nat.add_mod_mod, Nat.mod_add_mod]
  congr 1
  omega

theorem pair_add (x y : ℕ) : tri (x+y) = (tag x + pair y)%29 := by
  unfold tri pair tag
  rw [Nat.add_mod_mod, Nat.mod_add_mod]
  congr 1
  omega

theorem tri_add (x y z : ℕ) : tri (x+y+z) = (tag x + tag y + tag z)%29 := by
  rw [add_assoc, pair_add, tag_add, Nat.add_mod_mod, add_assoc]

theorem col_add (x y : ℕ) : col (x+y) = (col x+col y)%13 := Nat.add_mod _ _ _

theorem col_three (x y z : ℕ) : col (x+y+z) = (col x+col y+col z)%13 := by
  rw [col_add, col_add, Nat.mod_add_mod]

/-- Each scale is a multiple of 377. -/
def scale (j : ℕ) := 37700000000 * 10000^j

theorem scale_succ (j : ℕ) : scale (j+1) = 10000 * scale j := by
  unfold scale
  rw [pow_succ]
  ring

theorem scale_min (j : ℕ) : 37700000000 + j ≤ scale j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [scale_succ]; omega

theorem scale_mono : Monotone scale := by
  apply monotone_nat_of_le_succ
  intro j
  rw [scale_succ]
  omega

theorem scale_gap {i j : ℕ} (h : i < j) : 10000 * scale i ≤ scale j := by
  rw [← scale_succ]
  exact scale_mono h

theorem scale_mod (a j b : ℕ) :
    (a*scale j + b)%29 = b%29 ∧ (a*scale j + b)%13 = b%13 := by
  have h : a*scale j = 377 * (100000000 * a * 10000^j) := by unfold scale; ring
  rw [h]
  omega

theorem tiled (n : ℕ) (hn : 400 * scale 1 ≤ n) :
    ∃ j, 400 * scale (j+1) ≤ n ∧ n ≤ 4000000 * scale (j+1) := by
  have h : ∃ j, n < 400 * scale (j+1) := ⟨n,by have := scale_min (n+1); omega⟩
  have hm := Nat.find_spec h
  match e : Nat.find h with
  | 0 => rw [e] at hm; exact (Nat.not_lt_of_ge hn hm).elim
  | j+1 =>
    have lo := Nat.find_min h (show j < Nat.find h by omega)
    rw [e, scale_succ (j+1)] at hm
    exact ⟨j,by omega,by omega⟩

def sparse : List ℕ := [1,3,5,7,9,10,12,13,15]
def labels : List ℕ := 0 :: sparse
def wings : List ℕ := [1,12,13]
def controls : List ℕ := [3,7,9,10,15]
def special : List ℕ := [3,7,9]

def colour (t : ℕ) : ℕ :=
  if t = 5 then 10 else if t = 9 then 6 else if t = 10 then 9 else
  if t = 13 then 3 else 0

def anchor (t : ℕ) : ℕ :=
  if t = 3 then 286 else if t = 7 then 377 else if t = 9 then 292 else
  if t = 10 then 61 else 182

def pin (j : ℕ) := 450 * scale j + 114
def test (j : ℕ) := 3000 * scale j + 361

/-- In the middle interval only colour zero is retained. Its low
complement excludes precisely this colour. -/
def Dense (x : ℕ) : Prop := ∃ j,
  (scale j ≤ x ∧ x ≤ 1480 * scale j ∧
    (1100 * scale j ≤ x → x ≤ 1300 * scale j → col x ≠ 0)) ∨
  (1750 * scale j ≤ x ∧ x ≤ 1850 * scale j ∧ col x = 0) ∨
  (3020 * scale j ≤ x ∧ x ≤ 5000000 * scale j)

def Wing (x : ℕ) : Prop := ∃ j,
  (960 * scale j ≤ x ∧ x ≤ 1040 * scale j) ∨
  (1960 * scale j ≤ x ∧ x ≤ 2040 * scale j)

/-- With the single extra point 0, for short sums. -/
structure Point (x : ℕ) : Prop where
  label : tag x ∈ labels
  tint : tag x ≠ 0 → col x = colour (tag x)
  dense : tag x = 0 → Dense x
  wing : tag x = 1 → Wing x
  spike : tag x = 5 → ∃ j, x = pin j
  fixed : tag x ∈ controls → x = anchor (tag x) ∨ (tag x = 7 ∧ x = 0)

/-- Our actual example consists exclusively of positive integers. -/
def A : Set ℕ := {x | Point x ∧ 0 < x}

theorem pin_data (j : ℕ) : tag (pin j) = 5 ∧ col (pin j) = 10 := by
  unfold tag col pin
  rw [add_assoc, (scale_mod 450 j (114+7)).1, (scale_mod 450 j 114).2]
  decide

theorem test_data (j : ℕ) : tri (test j) = 5 ∧ col (test j) = 10 := by
  unfold tri col test
  rw [add_assoc, (scale_mod 3000 j (361+21)).1, (scale_mod 3000 j 361).2]
  decide

theorem tag_anchor {t : ℕ} (ht : t ∈ controls) :
    tag (anchor t) = t ∧ col (anchor t) = colour t ∧ 0 < anchor t ∧ anchor t ≤ 377 := by
  have h : ∀ r ∈ controls, tag (anchor r) = r ∧ col (anchor r) = colour r ∧
      0 < anchor r ∧ anchor r ≤ 377 := by decide
  exact h t ht

theorem zero_point : Point 0 := by
  refine ⟨by decide,fun _ => by decide, ?_, ?_, ?_, fun _ => .inr ⟨rfl,rfl⟩⟩ <;>
    simp [tag]

theorem Point.unique {x t : ℕ} (hx : Point x) (ht : t ∈ controls)
    (ht7 : t ≠ 7) (he : tag x = t) : x = anchor t := by
  subst t
  exact (hx.fixed ht).resolve_right (fun h => ht7 h.1)

theorem anchor_mem {t : ℕ} (ht : t ∈ controls) : anchor t ∈ A := by
  obtain ⟨h,c,u,_⟩ := tag_anchor ht
  have h₁ : ∀ r ∈ controls, r ∈ labels ∧ r ≠ 0 ∧ r ≠ 1 ∧ r ≠ 5 := by decide
  obtain ⟨l,i,k,m⟩ := h₁ _ ht
  refine ⟨⟨h.symm ▸ l,fun _ => by rw [h,c],?_,?_,?_,fun _ => .inl (by rw [h])⟩,u⟩
  · rw [h]; intro; contradiction
  · rw [h]; intro; contradiction
  · rw [h]; intro; contradiction

theorem pin_mem (j : ℕ) : pin j ∈ A := by
  obtain ⟨h,c⟩ := pin_data j
  refine ⟨⟨by rw [h]; decide,fun _ => by rw [h,c]; rfl,?_,?_,fun _ => ⟨j,rfl⟩,?_⟩,?_⟩
  · rw [h]; simp
  · rw [h]; simp
  · rw [h]; simp [controls]
  · unfold pin; omega

theorem dense_mem {x : ℕ} (h : tag x = 0) (d : Dense x) : x ∈ A := by
  refine ⟨⟨by rw [h]; decide,?_,fun _ => d,?_,?_,?_⟩,?_⟩
  · exact fun a => (a h).elim
  · rw [h]; simp
  · rw [h]; simp
  · rw [h]; simp [controls]
  · by_contra! e
    have : x = 0 := by omega
    subst x
    revert h
    decide

theorem wing_mem {t x : ℕ} (ht : t ∈ wings) (h : tag x = t)
    (c : col x = colour t) (w : t = 1 → Wing x) : x ∈ A := by
  have h₁ : ∀ r ∈ wings, r ∈ labels ∧ r ≠ 5 ∧ r ≠ 7 ∧ r ∉ controls := by decide
  obtain ⟨l,i,k,m⟩ := h₁ _ ht
  refine ⟨⟨by rw [h]; exact l,fun _ => by rw [h,c],?_,?_,?_,?_⟩,?_⟩
  · rw [h]; simp [wings] at ht; intro; omega
  · rw [h]; exact w
  · rw [h]; intro; contradiction
  · rw [h]; intro; contradiction
  · by_contra! e
    have : x = 0 := by omega
    subst x
    exact k h.symm

end RichBasis.Linear
