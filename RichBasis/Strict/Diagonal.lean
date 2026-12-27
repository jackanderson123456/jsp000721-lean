import RichBasis.Threshold.Supply

/-!
# Discarding tuples with repeated entries
-/

namespace RichBasis.Strict

open Finset Threshold
noncomputable section
open scoped Classical


variable {h n R t N D W : ℕ} {A : Set ℕ}

/-- Only a bounded range of auxiliary parameters t is needed at a single stage. -/
def Bounded (A : Set ℕ) (h D N W : ℕ) : Prop :=
  ∀ n ≥ N, ∀ t ≤ W, t^D ≤ n → t^6 * (n+1)^(h-2) ≤ (allReps A h n).card

def candidates (A : Set ℕ) (R h n : ℕ) :=
  (fresh A R h n).filter Function.Injective

theorem cand_sum (A : Set ℕ) (R h n : ℕ) : Sums (candidates A R h n) n :=
  fun _ hx => fresh_sum A R h n _ (mem_filter.mp hx).1

theorem mem_cand {x : Tuple h} :
    x ∈ candidates A R h n ↔
      (∀ i, x i ∈ A ∧ R < x i) ∧ (∑ i, x i = n) ∧ Function.Injective x := by
  rw [candidates,mem_filter,mem_fresh,and_assoc]

theorem recover_diagonal {i j : Fin h} (ne : i ≠ j) {x y : Tuple h}
    (sx : ∑ k, x k = n) (sy : ∑ k, y k = n)
    (dx : x i = x j) (dy : y i = y j)
    (eq : ∀ k, k ≠ i → k ≠ j → x k = y k) : x i = y i := by
  let E := (univ.erase i).erase j
  have rest : ∑ k ∈ E, x k = ∑ k ∈ E, y k := by
    apply sum_congr rfl
    intro k hk
    obtain ⟨kj,mi⟩ := mem_erase.mp hk
    exact eq k (mem_erase.mp mi).1 kj
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
  rw [← add_sum_erase _ x (mem_univ i),← add_sum_erase _ x hj] at sx
  rw [← add_sum_erase _ y (mem_univ i),← add_sum_erase _ y hj] at sy
  unfold E at rest
  omega

theorem diagonal_bound (A : Set ℕ) (R h n : ℕ) :
    #(fresh A R h n) ≤ #(candidates A R h n) + h*h*(n+1)^(h-2) := by
  let F := fresh A R h n
  let D := fun z : Fin h × Fin h => F.filter fun x => z.1 ≠ z.2 ∧ x z.1 = x z.2
  have small : ∀ z ∈ univ, #(D z) ≤ (n+1)^(h-2) := by
    rintro ⟨i,j⟩ _
    by_cases e : i = j
    · subst j; simp [D]
    have b : Sums (D (i,j)) n := fun _ hx => fresh_sum A R h n _ (mem_filter.mp hx).1
    have p := two_free (Q := 1) b i j e (fun _ => 0) (fun _ _ => by decide)
      (fun x hx y hy _ => recover_diagonal e (b x hx) (b y hy)
        (mem_filter.mp hx).2.2 (mem_filter.mp hy).2.2)
    rwa [one_mul] at p
  have s : F ⊆ candidates A R h n ∪ univ.biUnion D := by
    intro x hx
    by_cases b : Function.Injective x
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hx,b⟩))
    unfold Function.Injective at b
    push Not at b
    obtain ⟨i,j,eq,ne⟩ := b
    exact mem_union.mpr (.inr (mem_biUnion.mpr
      ⟨(i,j),mem_univ _,mem_filter.mpr ⟨hx,ne,eq⟩⟩))
  have u := card_biUnion_le_card_mul univ D _ small
  rw [card_univ,Fintype.card_prod,Fintype.card_fin] at u
  exact (card_le_card s).trans ((card_union_le _ _).trans (Nat.add_le_add_left u _))

theorem surplus (S : Bounded A h D N W) (hh : 2 ≤ h) (hn : N ≤ n)
    (tw : t ≤ W) (tall : t^D ≤ n) (ht : h+1 ≤ t) (hr : h*(R+1) ≤ t) :
    t^4 * (n+1)^(h-2) ≤ #(candidates A R h n) := by
  let v := (n+1)^(h-2)
  have pt : 3 ≤ t := by omega
  have d : t^5*v ≤ #(ordered (insert 0 A) h n) := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < t)
    rw [← mul_assoc,← pow_succ']
    exact (S n hn t tw tall).trans ((padding_bound A h n).trans (Nat.mul_le_mul_right _ ht))
  have f : h*h ≤ t^4 := by
    rw [← sq]
    exact (Nat.pow_le_pow_left (by omega : h ≤ t) 2).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have g : h*(R+1) ≤ t^4 := hr.trans (Nat.le_self_pow (by decide) _)
  have b : t^4+h*h+h*(R+1) ≤ t^5 := by
    have := Nat.mul_le_mul_left (t^4) pt
    rw [pow_succ t 4]; omega
  have u := Nat.mul_le_mul_right v b
  rw [add_mul,add_mul] at u
  have e := prefix_loss A hh R n
  have y := diagonal_bound A R h n
  unfold v at *
  omega

theorem get_cand (S : Bounded A h D N W) (hh : 2 ≤ h) (hn : N ≤ n)
    (tw : t ≤ W) (tall : t^D ≤ n) (ht : h+1 ≤ t) (hr : h*(R+1) ≤ t) :
    (candidates A R h n).Nonempty := by
  have pt : 0 < t := by omega
  exact card_pos.mp (lt_of_lt_of_le (by positivity) (surplus S hh hn tw tall ht hr))

theorem pick_large (b : Bounded A h D N W) (hh : 2 ≤ h) (hn : N ≤ n)
    (tw : t ≤ W) (tall : t^D ≤ n) (ht : h+1 ≤ t) (hl : 1 ≤ n) :
    ∃ z ∈ A, n < z ∧ z ≤ (h+1)*n := by
  have u : n ≤ (h+1)*n := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  obtain ⟨x,hx⟩ := get_cand b hh (hn.trans u) tw (tall.trans u) ht
    (by simpa using Nat.le_of_succ_le ht : h*(0+1) ≤ t)
  by_contra! no
  have ub (i) (_ : i ∈ (univ : Finset (Fin h))) : x i ≤ n := by
    by_contra! e
    exact (no _ ((mem_cand.mp hx).1 i).1 (by omega)).not_ge
      ((cand_sum _ _ _ _).bound hx i)
  have d := sum_le_card_nsmul univ x n ub
  rw [(mem_cand.mp hx).2.1,card_univ,Fintype.card_fin,smul_eq_mul,Nat.add_mul,one_mul] at d
  omega

end
end RichBasis.Strict
