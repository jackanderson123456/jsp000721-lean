import RichBasis.Strict.Diagonal

/-!
# A separated set of distinct large summands
-/

namespace RichBasis.Strict

open Finset Threshold
noncomputable section
open scoped Classical


variable {h n L t N D W : ℕ} {A : Set ℕ}

def Separated (h L : ℕ) (Z : Finset ℕ) : Prop :=
  ∀ T : Multiset ℕ, T.card ≤ h → (∀ x ∈ T, x ∈ Z) → T.sum ≤ Z.val.sum + L →
    T = Z.val ∨ T.sum + L < Z.val.sum

theorem empty_sep (h L : ℕ) : Separated h L ∅ := by
  intro T _ m _
  left
  by_contra e
  obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero (s := T) e
  exact notMem_empty _ (m x hx)

theorem insert_sep (hh : 2 ≤ h) {Z : Finset ℕ} (s : Separated h L Z)
    {z : ℕ} (g : h*(Z.val.sum+L) < z) : Separated h L (insert z Z) := by
  have b : Z.val.sum+L < z := (Nat.le_mul_of_pos_left _ (by omega : 0 < h)).trans_lt g
  have ne : z ∉ Z := by
    intro v
    have e : z ≤ Z.val.sum := Multiset.le_sum_of_mem v
    omega
  have ins : (insert z Z).val = z ::ₘ Z.val := by simp [ne]
  intro T k m y
  rw [ins,Multiset.sum_cons] at y ⊢
  by_cases e : z ∈ T
  · obtain ⟨S,rfl⟩ := Multiset.exists_cons_of_mem e
    rw [Multiset.sum_cons] at y ⊢
    rw [Multiset.card_cons] at k
    have q (x) (a : x ∈ S) : x ∈ Z := by
      rcases mem_insert.mp (m x (Multiset.mem_cons.mpr (.inr a))) with v|v
      · have := Multiset.le_sum_of_mem a; omega
      · exact v
    rcases s S (by omega) q (by omega) with w|w
    · exact .inl (by rw [w])
    · exact .inr (by omega)
  · have q (x) (hx : x ∈ T) : x ≤ Z.val.sum := by
      have a : x ∈ Z := (mem_insert.mp (m x hx)).resolve_left (fun r => e (r ▸ hx))
      exact Multiset.le_sum_of_mem a
    have l := Multiset.sum_le_card_nsmul T Z.val.sum q
    rw [smul_eq_mul] at l
    have a := l.trans (Nat.mul_le_mul_right _ k)
    have u := Nat.le_mul_of_pos_left L (by omega : 0 < h)
    rw [Nat.mul_add] at g
    exact .inr (by omega)

/-- Only h and the number of chosen terms enter this coefficient. -/
def budget (h : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => budget h d + (h+1)*h*(budget h d+1)

theorem separated_set (S : Bounded A h D N W) (hh : 2 ≤ h) (hn : N ≤ L)
    (tw : t ≤ W) (pos : 0 < L) (ht : h+1 ≤ t) (l : t^D ≤ L) (d : ℕ) :
    ∃ Z : Finset ℕ, #Z = d ∧ (∀ z ∈ Z, z ∈ A ∧ L < z) ∧
      Separated h L Z ∧ Z.val.sum ≤ budget h d*L := by
  induction d with
  | zero => exact ⟨∅,rfl,by simp,empty_sep _ _,by simp [budget]⟩
  | succ d ih =>
    obtain ⟨Z,k,m,s,u⟩ := ih
    have a : L ≤ h*(Z.val.sum+L) :=
      (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (by omega))
    obtain ⟨z,hz,b,g⟩ := pick_large S hh (hn.trans a) tw (l.trans a) ht (pos.trans_le a)
    have t' : Z.val.sum + L < z :=
      (Nat.le_mul_of_pos_left _ (by omega : 0 < h)).trans_lt b
    have ne : z ∉ Z := by
      intro v
      have e : z ≤ Z.val.sum := Multiset.le_sum_of_mem v
      omega
    refine ⟨insert z Z,by rw [card_insert_of_notMem ne,k],?_,insert_sep hh s b,?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl|q
      · exact ⟨hz,a.trans_lt b⟩
      · exact m _ q
    · have i : (insert z Z).val = z ::ₘ Z.val := by simp [ne]
      rw [i,Multiset.sum_cons,budget]
      calc
        _ ≤ (h+1)*(h*(budget h d*L+L)) + budget h d*L :=
          Nat.add_le_add (g.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
            (Nat.add_le_add_right u L)))) u
        _ = _ := by ring

end
end RichBasis.Strict
