import RichBasis.Density

/-!
# Choosing an infinite deletion and controlling blocked pairs

At step j the parameter is m(j+1)(j+2). Each deletion either occurs
where the whole set has small density, or comes with many safe differences.
-/

namespace RichBasis.Thinning

open Finset Filter

def weight (m j : ℕ) := m * (j+1) * (j+2)

def Test (A : Set ℕ) (P x w : ℕ) : Prop :=
  x ∈ A ∧ P < x ∧
    ((∀ n, x ≤ n → w*(part A n).card ≤ n+1) ∨ Pattern A P x w)

private theorem pick_test {A : Set ℕ} (ha : A.Infinite) (P w : ℕ) (hw : 1 ≤ w) :
    ∃ x, Test A P x w := by
  by_cases h : Dense A
  · obtain ⟨x,hx,hp,ht⟩ := h.pattern P w
    exact ⟨x,hx,hp,.inr ht⟩
  · obtain ⟨N,hN⟩ := eventually_atTop.mp (sparse h hw)
    obtain ⟨x,hx,hp⟩ := ha.exists_gt (P+N)
    exact ⟨x,hx,by omega,.inl (fun n hn => hN n (by omega))⟩

structure Deletion (A : Set ℕ) (m : ℕ) where
  x : ℕ → ℕ
  P : ℕ → ℕ
  step : ∀ j, Test A (P j) (x j) (weight m j)
  prev : ∀ j, x j ≤ P (j+1)
  size : ∀ j, weight m j * (j+1) ≤ P j

namespace Deletion

variable {A : Set ℕ} {m : ℕ}

theorem exists_deletion (ha : A.Infinite) (hm : 1 ≤ m) : Nonempty (Deletion A m) := by
  have h (j P : ℕ) : ∃ x, Test A P x (weight m j) :=
    pick_test ha P _ (by unfold weight; exact Nat.mul_pos (Nat.mul_pos hm (by omega)) (by omega))
  choose f hf using h
  let P : ℕ → ℕ := Nat.rec (weight m 0 * (0+1))
    (fun j p => f j p + weight m (j+1) * (j+1+1))
  have hs (j : ℕ) : P (j+1) = f j (P j) + weight m (j+1) * (j+1+1) := rfl
  refine ⟨fun j => f j (P j),P,fun j => hf _ _,?_,?_⟩
  · intro j
    rw [hs]
    exact Nat.le_add_right _ _
  · rintro (_|j)
    · exact le_rfl
    · rw [hs]; omega

variable (d : Deletion A m)

def kept : Set ℕ := A \ Set.range d.x

theorem sub : d.kept ⊆ A := Set.sdiff_subset

theorem increasing : StrictMono d.x := by
  apply strictMono_nat_of_lt_succ
  exact fun j => (d.prev j).trans_lt (d.step (j+1)).2.1

theorem unbounded_diff : (A \ d.kept).Infinite := by
  refine (Set.infinite_range_of_injective d.increasing.injective).mono ?_
  rintro x ⟨j,rfl⟩
  exact ⟨(d.step j).1, fun h => h.2 ⟨j,rfl⟩⟩

theorem safe {j y : ℕ} (hy : y ∈ A) (hl : d.P j < y) (hu : y < d.x j) : y ∈ d.kept := by
  refine ⟨hy,?_⟩
  rintro ⟨i,rfl⟩
  have hij : i < j := d.increasing.lt_iff_lt.mp hu
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  exact (not_lt.mpr ((d.increasing.monotone (by omega : i ≤ k)).trans (d.prev k))) hl

/-- Partners in the retained set for which no replacement pair exists. -/
noncomputable def blocked (j n : ℕ) : Finset ℕ := by
  classical
  exact (part d.kept n).filter (fun a =>
    ¬ ∃ y ∈ d.kept, ∃ z ∈ d.kept, d.x j + a = y+z)

theorem mem_blocked {j n a : ℕ} :
    a ∈ d.blocked j n ↔ (a ∈ d.kept ∧ a ≤ n) ∧
      ¬ ∃ y ∈ d.kept, ∃ z ∈ d.kept, d.x j + a = y+z := by
  classical
  simp only [blocked,mem_filter,mem_part]

private theorem no_collision {j n a b u v : ℕ}
    (ha : a ∈ d.blocked j n) (hb : b ∈ d.blocked j n)
    (huv : u < v) (he : u+a = v+b)
    (ht : ∃ y ∈ A, d.P j < y ∧ y+v = d.x j+u) : False := by
  obtain ⟨y,hy,hp,he'⟩ := ht
  have hy' := d.safe hy hp (by omega : y < d.x j)
  exact ((d.mem_blocked.mp hb).2) ⟨y,hy',a,(d.mem_blocked.mp ha).1.1,by omega⟩

theorem blocked_bound {j n : ℕ} (hn : d.x j ≤ n) :
    weight m j * (d.blocked j n).card ≤ 2*(n+1) := by
  rcases (d.step j).2.2 with h | ⟨T,hT,h0,ht⟩
  · have hsub : d.blocked j n ⊆ part A n := by
      intro x hx
      obtain ⟨⟨ha,hu⟩,_⟩ := d.mem_blocked.mp hx
      exact mem_part.mpr ⟨d.sub ha,hu⟩
    exact (Nat.mul_le_mul_left _ (card_le_card hsub)).trans ((h n hn).trans (by omega))
  · have hc : (T ×ˢ d.blocked j n).card ≤ (range (2*(n+1))).card := by
      apply card_le_card_of_injOn (fun p => p.1+p.2)
      · rintro ⟨u,a⟩ h
        obtain ⟨hu,ha⟩ := mem_product.mp h
        obtain ⟨y,_,_,he⟩ := ht 0 h0 u hu (by omega)
        have := (d.mem_blocked.mp ha).1.2
        apply mem_range.mpr
        change u+a < 2*(n+1)
        omega
      · rintro ⟨u,a⟩ h ⟨v,b⟩ h' he
        obtain ⟨hu,ha⟩ := mem_product.mp h
        obtain ⟨hv,hb⟩ := mem_product.mp h'
        change u+a = v+b at he
        rcases lt_trichotomy u v with hlt|rfl|hgt
        · exact (d.no_collision ha hb hlt he (ht _ hu _ hv hlt.le)).elim
        · rw [Nat.add_left_cancel he]
        · exact (d.no_collision hb ha hgt he.symm (ht _ hv _ hu hgt.le)).elim
    rw [card_product,card_range] at hc
    exact (Nat.mul_le_mul_right _ hT).trans hc

/-- Budget for the second term when x j is the latest deletion used. -/
noncomputable def partners (j n : ℕ) : Finset ℕ :=
  if d.x j ≤ n then d.blocked j n ∪ (range (j+1)).image d.x else ∅

theorem partner_bound (j n : ℕ) :
    weight m j * (d.partners j n).card ≤ 3*(n+1) := by
  unfold partners
  split
  next h =>
    have hc : ((range (j+1)).image d.x).card ≤ j+1 :=
      card_image_le.trans (card_range _).le
    have hu := (card_union_le (d.blocked j n) ((range (j+1)).image d.x)).trans
      (Nat.add_le_add_left hc _)
    have hs := Nat.mul_le_mul_left (weight m j) hu
    rw [Nat.mul_add] at hs
    have := d.blocked_bound h; have := d.size j; have := (d.step j).2.1
    omega
  next => simp

end Deletion
end RichBasis.Thinning
