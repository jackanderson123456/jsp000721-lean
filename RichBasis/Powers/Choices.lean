import RichBasis.Powers.Integers
import Mathlib.Algebra.BigOperators.Fin

/-!
# Counting distinct representations

One term is fixed. Of the m remaining labels, every label
except a chosen pivot gets a free progression of candidates.
The sum determines the last term, and its label follows by
cancellation. Since all the labels differ, the resulting
unordered sets distinguish the choices.
-/

namespace RichBasis.Powers

open Finset
noncomputable section
variable {m : ℕ}
variable {n i a b : ℕ}

def Count (m n i : ℕ) : Prop :=
  quota m i ^ (m-1) ≤ (reps (A m) (m+1) n).card

theorem sum_except {α : Type} [AddCommMonoid α] (p : Fin m)
    (u : Fin (m-1) ≃ (univ.erase p)) (r : Fin m → α) :
    (∑ j, r (u j).val) + r p = ∑ j, r j := by
  have h := u.sum_comp (fun j => r j.val)
  rw [sum_coe_sort] at h
  rw [h,sum_erase_add _ _ (mem_univ _)]

theorem pivot_tag (hm : 2 ≤ m) {r : Fin m → Label m}
    (p : Fin m) (u : Fin (m-1) ≃ (univ.erase p))
    (h : ∑ j, r j = stamp m m n) (f : Fin (m-1) → ℕ)
    (t : ∀ j, tag m (f j) = r (u j).val) (le : ∑ j, f j ≤ n) :
    tag m (n - ∑ j, f j) = r p := by
  apply add_left_cancel (a := ∑ j, r (u j).val)
  rw [sum_except,h]
  have e : (∑ j, r (u j).val) = stamp m (m-1) (∑ j, f j) := by
    rw [← sum_congr (s₁ := univ) rfl (fun j _ => t j),tag_sum,card_univ,Fintype.card_fin]
  rw [e,← stamp_add,Nat.add_sub_of_le le,Nat.sub_add_cancel (show 1 ≤ m by omega)]

theorem choices (hm : 2 ≤ m) (r : Fin m → Label m) (p : Fin m)
    (ha : a ∈ A m) (inj : Function.Injective r)
    (sep : ∀ j, r j ≠ tag m a) (total : ∑ j, r j = stamp m m n)
    (free : ∀ j, j ≠ p → ∀ x, b < x → x ≤ b + tick m i → tag m x = r j → x ∈ A m)
    (pivot : ∀ y, (m-1)*b ≤ y → y ≤ (m-1)*(b+tick m i) →
      y ≤ n ∧ (tag m (n-y) = r p → n-y ∈ A m)) :
    Count m (n+a) i := by
  classical
  have k : #(univ.erase p) = m-1 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  let u := (equivFinOfCardEq k).symm
  let j := fun l : Fin (m-1) => (u l).val
  have avoid (l : Fin (m-1)) : j l ≠ p := (mem_erase.mp (u l).property).1
  let f := fun (l : Fin (m-1)) (t : Fin (quota m i)) => point (r (j l)) b t.val
  have hf (l t) : tag m (f l t) = r (j l) := point_tag _ _ _
  have range (l t) : b < f l t ∧ f l t ≤ b + tick m i := point_range _ _ t
  have many : Many (A m) (m-1) (n+a) 0 (quota m i) := by
    apply Many.of_slots f
    · exact fun l t => ⟨free _ (avoid l) _ (range l t).1 (range l t).2 (hf l t),Nat.zero_le _⟩
    · intro l t l' t' e
      have g := congrArg (tag m) e
      rw [hf,hf] at g
      have h : l = l' := u.injective (Subtype.ext (inj g))
      subst l'
      exact ⟨rfl,Fin.ext (point_inj _ _ e)⟩
    · intro g
      let v := fun l => f l (g l)
      let y := ∑ l, v l
      have low : (m-1)*b ≤ y := by
        have t := sum_le_sum (s := univ) fun l _ => (range l (g l)).1.le
        rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at t
        exact t
      have high : y ≤ (m-1)*(b+tick m i) := by
        have t := sum_le_sum (s := univ) fun l _ => (range l (g l)).2
        rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at t
        exact t
      obtain ⟨le,hp⟩ := pivot y low high
      have tv : tag m (n-y) = r p := pivot_tag hm p u total v (fun l => hf l (g l)) le
      refine ⟨n-y,a,⟨hp tv,Nat.zero_le _⟩,⟨ha,Nat.zero_le _⟩,?_,?_,?_⟩
      · intro e
        exact sep p (tv.symm.trans (congrArg _ e))
      · intro l t
        constructor
        · intro e
          exact avoid l (inj ((hf l t).symm.trans ((congrArg _ e).trans tv)))
        · intro e
          exact sep _ ((hf l t).symm.trans (congrArg _ e))
      · exact congrArg (· + a) (Nat.add_sub_of_le le)
  have goal := many.mono (B := A m) fun _ h _ => h
  rw [show m-1+2 = m+1 by omega] at goal
  exact goal

end
end RichBasis.Powers
