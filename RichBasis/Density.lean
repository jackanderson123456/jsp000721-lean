import RichBasis.Basis
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Order.Filter.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Finite patterns at positive upper density

A positive upper density set contains finite sets of translated differences
of arbitrarily large size arbitrarily far out. We only use a short-shift
count and induction. No quantitative recurrence theorem is required.
-/

namespace RichBasis.Thinning

open Finset Filter

noncomputable def part (A : Set ℕ) (n : ℕ) : Finset ℕ := by
  classical
  exact (range (n+1)).filter (· ∈ A)

theorem mem_part {A : Set ℕ} {n x : ℕ} : x ∈ part A n ↔ x ∈ A ∧ x ≤ n := by
  classical
  simp [part, Nat.lt_succ_iff, and_comm]

/-- An integer formulation of positive upper density. -/
def Dense (A : Set ℕ) : Prop :=
  ∃ c : ℕ, 1 ≤ c ∧ ∀ N : ℕ, ∃ n ≥ N, n+1 ≤ c*(part A n).card

def common (A : Set ℕ) (d : ℕ) : Set ℕ := {x | x ∈ A ∧ x+d ∈ A}

variable {A : Set ℕ}

theorem sparse (ha : ¬ Dense A) {m : ℕ} (hm : 1 ≤ m) :
    ∀ᶠ n : ℕ in atTop, m*(part A n).card ≤ n+1 := by
  by_contra h
  apply ha
  refine ⟨m,hm,?_⟩
  intro N
  by_contra hn
  exact h (eventually_atTop.mpr ⟨N,fun n he => by
    by_contra! h'
    exact hn ⟨n,he,h'.le⟩⟩)

private theorem gaps {U : Finset ℕ} {n m : ℕ} (hu : ∀ x ∈ U, x ≤ n)
    (hg : ∀ x ∈ U, ∀ y ∈ U, x < y → x + m ≤ y) :
    U.card * m ≤ n+m+1 := by
  let f (p : ℕ × ℕ) := p.1+p.2
  have h : (U ×ˢ range m).card ≤ (range (n+m+1)).card := by
    apply card_le_card_of_injOn f
    · rintro ⟨x,i⟩ hp
      obtain ⟨hx,hi⟩ := mem_product.mp hp
      have := hu x hx; have := mem_range.mp hi
      apply mem_range.mpr
      change x+i < n+m+1
      omega
    · rintro ⟨x,i⟩ hp ⟨y,j⟩ hq he
      obtain ⟨hx,hi⟩ := mem_product.mp hp
      obtain ⟨hy,hj⟩ := mem_product.mp hq
      have := mem_range.mp hi; have := mem_range.mp hj
      change x+i = y+j at he
      rcases lt_trichotomy x y with h|h|h
      · have := hg x hx y hy h; omega
      · have hij : i = j := by omega
        rw [h,hij]
      · have := hg y hy x hx h; omega
  simpa only [card_product, card_range] using h

private theorem shift_estimate (A : Set ℕ) (m n : ℕ) :
    m * (part A n).card ≤ n+m+1 + m *
      ∑ i ∈ range m, (part (common A (i+1)) n).card := by
  classical
  let V := (range m).biUnion (fun i => part (common A (i+1)) n)
  let U := part A n \ V
  have hg : U.card * m ≤ n+m+1 := by
    apply gaps
    · exact fun x hx => (mem_part.mp (mem_sdiff.mp hx).1).2
    intro x hx y hy hlt
    by_contra! h
    obtain ⟨hx',hv⟩ := mem_sdiff.mp hx
    obtain ⟨hxa,hxn⟩ := mem_part.mp hx'
    have hya := (mem_part.mp (mem_sdiff.mp hy).1).1
    apply hv
    apply mem_biUnion.mpr
    refine ⟨y-x-1,mem_range.mpr (by omega),mem_part.mpr ⟨⟨hxa,?_⟩,hxn⟩⟩
    rwa [show x+(y-x-1+1) = y by omega]
  have hu : (part A n).card ≤ U.card + V.card := by
    refine (card_le_card (t := U ∪ V) ?_).trans (card_union_le _ _)
    intro x hx
    by_cases he : x ∈ V
    · exact mem_union_right _ he
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,he⟩)
  have hv : V.card ≤ ∑ i ∈ range m, (part (common A (i+1)) n).card := card_biUnion_le
  rw [mul_comm] at hg
  exact (Nat.mul_le_mul_left _ hu).trans (by
    rw [Nat.mul_add]
    exact Nat.add_le_add hg (Nat.mul_le_mul_left _ hv))

theorem Dense.shift (ha : Dense A) : ∃ d, 0 < d ∧ Dense (common A d) := by
  obtain ⟨c,hc,hf⟩ := ha
  let m := 4*c
  have hm : 1 ≤ m := by unfold m; omega
  by_contra he
  have hsmall : ∀ᶠ n : ℕ in atTop, ∀ i ∈ range m,
      (m*m) * (part (common A (i+1)) n).card ≤ n+1 := by
    apply (eventually_all_finset _).mpr
    intro i _
    exact sparse (fun h => he ⟨i+1,by omega,h⟩) (Nat.mul_pos hm hm)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hsmall
  obtain ⟨n,hn,hu⟩ := hf (N+m)
  have hs := sum_le_sum (s := range m) (hN n (by omega))
  rw [← Finset.mul_sum, sum_const, card_range, Nat.nsmul_eq_mul, mul_assoc] at hs
  have ht := Nat.le_of_mul_le_mul_left hs hm
  have h := shift_estimate A m n
  have hv : 4*(n+1) ≤ m*(part A n).card := by
    unfold m
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ hu
  omega

theorem Dense.large (ha : Dense A) (P : ℕ) : ∃ x ∈ A, P < x := by
  obtain ⟨c,_,h⟩ := ha
  obtain ⟨n,hn,hs⟩ := h (c*(P+1))
  by_contra he
  have hsub : part A n ⊆ range (P+1) := by
    intro x hx
    exact mem_range.mpr (by
      have := (mem_part.mp hx).1
      by_contra! h'
      exact he ⟨x,this,by omega⟩)
  have hc := card_le_card hsub
  rw [card_range] at hc
  have := Nat.mul_le_mul_left c hc
  omega

/-- All downward differences from T are realized in A below x and above P. -/
def Pattern (A : Set ℕ) (P x m : ℕ) : Prop :=
  ∃ T : Finset ℕ, m ≤ T.card ∧ 0 ∈ T ∧ ∀ a ∈ T, ∀ b ∈ T, a ≤ b →
    ∃ y ∈ A, P < y ∧ y+b = x+a

theorem Dense.pattern (ha : Dense A) (P m : ℕ) :
    ∃ x ∈ A, P < x ∧ Pattern A P x m := by
  induction m generalizing A with
  | zero =>
    obtain ⟨x,hx,hp⟩ := ha.large P
    refine ⟨x,hx,hp,{0},Nat.zero_le _,mem_singleton_self _,?_⟩
    intro a ha b hb _
    rw [mem_singleton.mp ha, mem_singleton.mp hb]
    exact ⟨x,hx,hp,rfl⟩
  | succ m ih =>
    obtain ⟨d,hd,hdense⟩ := ha.shift
    obtain ⟨x,hx,hp,T,hT,h0,ht⟩ := ih hdense
    let S := T.image (fun a => a+d)
    have hmem {a : ℕ} : a ∈ S ↔ ∃ t ∈ T, t+d = a := mem_image
    have hne : 0 ∉ S := by
      intro h
      obtain ⟨t,_,he⟩ := hmem.mp h
      omega
    have hcard : S.card = T.card := card_image_of_injective _ (fun _ _ e => Nat.add_right_cancel e)
    refine ⟨x+d,hx.2,by omega,insert 0 S,?_,mem_insert_self _ _,?_⟩
    · rw [card_insert_of_notMem hne,hcard]; omega
    intro a h₁ b h₂ hab
    rcases mem_insert.mp h₂ with rfl|hb
    · exact ⟨x+d,hx.2,by omega,by omega⟩
    obtain ⟨v,hv,rfl⟩ := hmem.mp hb
    rcases mem_insert.mp h₁ with rfl|hu
    · obtain ⟨y,hy,hp',he⟩ := ht 0 h0 v hv (by omega)
      exact ⟨y,hy.1,hp',by omega⟩
    · obtain ⟨u,hu',rfl⟩ := hmem.mp hu
      obtain ⟨y,hy,hp',he⟩ := ht u hu' v hv (by omega)
      exact ⟨y+d,hy.2,by omega,by omega⟩

end RichBasis.Thinning
