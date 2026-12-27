import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Representations without ordering multiplicities

The basis condition allows repetitions and short sums. For the lower bound
we count only sets of exactly the indicated size. Every free coordinate
will have its own range, disjoint from both of the final summands.
-/

namespace RichBasis

open Finset

/-- All unordered representations by exactly `h` distinct elements of `A`. -/
noncomputable def reps (A : Set ℕ) (h n : ℕ) : Finset (Finset ℕ) := by
  classical
  exact ((range (n+1)).powersetCard h).filter fun S =>
    (∀ a ∈ S, a ∈ A) ∧ ∑ a ∈ S, a = n

theorem mem_reps {A : Set ℕ} {h n : ℕ} {S : Finset ℕ} :
    S ∈ reps A h n ↔ S.card = h ∧ (∀ a ∈ S, a ∈ A) ∧ ∑ a ∈ S, a = n := by
  classical
  simp only [reps, mem_filter, mem_powersetCard]
  constructor
  · exact fun H => ⟨H.1.2, H.2⟩
  rintro ⟨hc, ha, hs⟩
  refine ⟨⟨?_, hc⟩, ha, hs⟩
  intro x hx
  apply mem_range.mpr
  rw [← hs]
  exact Nat.lt_succ_of_le (single_le_sum (f := fun a : ℕ => a) (by intros; omega) hx)

/-- A lower bound which survives cutting off the elements smaller than `s`. -/
def Many (A : Set ℕ) (k n s q : ℕ) : Prop :=
  q ^ k ≤ (reps {x | x ∈ A ∧ s ≤ x} (k+2) n).card

theorem Many.mono {A B : Set ℕ} {k n s q : ℕ} (h : Many A k n s q)
    (hAB : ∀ x ∈ A, s ≤ x → x ∈ B) : q ^ k ≤ (reps B (k+2) n).card := by
  refine le_trans h (card_le_card ?_)
  intro S hs
  obtain ⟨hc,ha,hn⟩ := mem_reps.mp hs
  exact mem_reps.mpr ⟨hc, fun x hx => hAB x (ha x hx).1 (ha x hx).2, hn⟩

theorem Many.of_slots {A : Set ℕ} {k n s q : ℕ}
    (x : Fin k → Fin q → ℕ)
    (hx : ∀ i j, x i j ∈ A ∧ s ≤ x i j)
    (hinj : ∀ i j u v, x i j = x u v → i = u ∧ j = v)
    (fill : ∀ f : Fin k → Fin q, ∃ a b : ℕ,
      (a ∈ A ∧ s ≤ a) ∧ (b ∈ A ∧ s ≤ b) ∧ a ≠ b ∧
      (∀ i j, x i j ≠ a ∧ x i j ≠ b) ∧
      (∑ i, x i (f i)) + a + b = n) :
    Many A k n s q := by
  classical
  choose a b hab using fill
  let F (f : Fin k → Fin q) := insert (a f) (insert (b f)
    (univ.image (fun i => x i (f i))))
  have hF (f : Fin k → Fin q) : F f ∈ reps {t | t ∈ A ∧ s ≤ t} (k+2) n := by
    obtain ⟨ha,hb,hne,hsep,hs⟩ := hab f
    have hi : Function.Injective (fun i => x i (f i)) :=
      fun _ _ e => (hinj _ _ _ _ e).1
    have hn₁ : a f ∉ insert (b f) (univ.image (fun i => x i (f i))) := by
      simp only [mem_insert, mem_image]
      rintro (e|⟨i,_,e⟩)
      · exact hne e
      · exact (hsep i (f i)).1 e
    have hn₂ : b f ∉ univ.image (fun i => x i (f i)) := by
      simp only [mem_image]
      rintro ⟨i,_,e⟩
      exact (hsep i (f i)).2 e
    apply mem_reps.mpr
    unfold F
    refine ⟨?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hn₁, card_insert_of_notMem hn₂, card_image_of_injective _ hi]
      simp
    · intro y hy
      simp only [mem_insert, mem_image] at hy
      rcases hy with rfl|rfl|⟨i,_,rfl⟩
      · exact ha
      · exact hb
      · exact hx _ _
    · rw [sum_insert hn₁, sum_insert hn₂, sum_image hi.injOn]
      omega
  have hiF : Function.Injective F := by
    intro f g e
    funext i
    have h : x i (f i) ∈ F g := by
      rw [← e]
      exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))
    simp only [F, mem_insert, mem_image] at h
    obtain ⟨_,_,_,hsep,_⟩ := hab g
    rcases h with h | h | ⟨j,_,he⟩
    · exact ((hsep i (f i)).1 h).elim
    · exact ((hsep i (f i)).2 h).elim
    · obtain ⟨rfl,hj⟩ := hinj _ _ _ _ he
      exact hj.symm
  have H := card_le_card_of_injOn (s := univ)
    (t := reps {t | t ∈ A ∧ s ≤ t} (k+2) n)
    F (fun f _ => hF f) hiF.injOn
  simpa [Many, Fintype.card_fun] using H

end RichBasis
