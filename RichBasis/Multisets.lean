import RichBasis.Deletion
import RichBasis.Problem

/-!
# Counting losses with multiplicity

A representation is charged only if its length ceases to be available.
We work with all multisets of at most h terms, including repetitions.
-/

namespace RichBasis.Thinning

open Finset

def Represented (B : Set ℕ) (r n : ℕ) :=
  ∃ T : Multiset ℕ, (∀ x ∈ T, x ∈ B) ∧ T.card = r ∧ T.sum = n

noncomputable def lost (A B : Set ℕ) (h n : ℕ) : Finset (Multiset ℕ) := by
  classical
  exact (allReps A h n).filter (fun T => ¬Represented B T.card n)

theorem mem_lost {A B : Set ℕ} {h n : ℕ} {T : Multiset ℕ} :
    T ∈ lost A B h n ↔ T ∈ allReps A h n ∧ ¬Represented B T.card n := by
  classical
  exact mem_filter

/-- Multisets of at most k elements from 0 to n. -/
private def words (n : ℕ) : ℕ → Finset (Multiset ℕ)
  | 0 => {0}
  | k+1 => words n k ∪ ((range (n+1) ×ˢ words n k).image (fun p => p.1 ::ₘ p.2))

private theorem words_bound (n k : ℕ) : (words n k).card ≤ (n+2)^k := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    rw [words]
    refine (card_union_le _ _).trans ?_
    refine (Nat.add_le_add le_rfl card_image_le).trans ?_
    rw [card_product,card_range,pow_succ]
    calc
      _ = (words n k).card * (n+2) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ih

private theorem in_words {T : Multiset ℕ} {k n : ℕ} (hc : T.card ≤ k)
    (hs : T.sum ≤ n) : T ∈ words n k := by
  induction k generalizing T with
  | zero =>
    have he := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
    simp [words, he]
  | succ k ih =>
    rw [words]
    by_cases he : T = 0
    · exact mem_union_left _ (ih (by simp [he]) hs)
    obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero he
    obtain ⟨U,rfl⟩ := Multiset.exists_cons_of_mem ha
    rw [Multiset.card_cons] at hc
    rw [Multiset.sum_cons] at hs
    apply mem_union_right
    apply mem_image.mpr
    exact ⟨(a,U), mem_product.mpr ⟨mem_range.mpr (by change a < n+1; omega),
      ih (by change U.card ≤ k; omega) (by change U.sum ≤ n; omega)⟩,rfl⟩

/-- Once the deleted term and a partner are fixed, encode at most k
further terms. In the nonspecial case the sum determines one last term. -/
private def completions (k n x a : ℕ) : Finset (Multiset ℕ) :=
  insert (x ::ₘ 0) (insert (x ::ₘ a ::ₘ 0)
    ((words n k).image (fun U => x ::ₘ a ::ₘ (n-(x+a+U.sum)) ::ₘ U)))

private theorem completion_bound (k n x a : ℕ) :
    (completions k n x a).card ≤ 3*(n+2)^k := by
  unfold completions
  refine (card_insert_le _ _).trans ?_
  have h : ((words n k).image (fun U => x ::ₘ a ::ₘ (n-(x+a+U.sum)) ::ₘ U)).card ≤
      (n+2)^k := card_image_le.trans (words_bound _ _)
  refine (Nat.add_le_add_right (card_insert_le _ _) 1).trans ?_
  have : 0 < (n+2)^k := by positivity
  omega

private theorem reconstruct {k n x a : ℕ} {U : Multiset ℕ}
    (hc : (x ::ₘ a ::ₘ U).card ≤ k+3) (hn : (x ::ₘ a ::ₘ U).sum = n) :
    x ::ₘ a ::ₘ U ∈ completions k n x a := by
  unfold completions
  apply mem_insert_of_mem
  by_cases he : U = 0
  · rw [he]
    exact mem_insert_self _ _
  obtain ⟨b,hb⟩ := Multiset.exists_mem_of_ne_zero he
  obtain ⟨T,rfl⟩ := Multiset.exists_cons_of_mem hb
  simp only [Multiset.card_cons] at hc
  simp only [Multiset.sum_cons] at hn
  apply mem_insert_of_mem
  apply mem_image.mpr
  refine ⟨T, in_words (by omega) (by omega), ?_⟩
  rw [show n-(x+a+T.sum) = b by omega]

namespace Deletion

variable {A : Set ℕ} {m : ℕ} (d : Deletion A m)

private theorem repeated_pair {n k i j : ℕ} {U : Multiset ℕ}
    (hij : i ≤ j)
    (hc : (d.x j ::ₘ d.x i ::ₘ U).card ≤ k+3)
    (hn : (d.x j ::ₘ d.x i ::ₘ U).sum = n) :
    ∃ r ∈ range (n+1), ∃ a ∈ d.partners r n,
      d.x j ::ₘ d.x i ::ₘ U ∈ completions k n (d.x r) a := by
  have hj : d.x j ≤ n := by rw [Multiset.sum_cons] at hn; omega
  have hj' : j ≤ d.x j := d.increasing.id_le j
  refine ⟨j,mem_range.mpr (by omega),d.x i,?_,reconstruct hc hn⟩
  rw [partners,if_pos hj]
  exact mem_union_right _ (mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩)

private theorem lost_code {k n : ℕ} {T : Multiset ℕ}
    (ht : T ∈ lost A d.kept (k+3) n) :
    ∃ j ∈ range (n+1), ∃ a ∈ d.partners j n,
      T ∈ completions k n (d.x j) a := by
  obtain ⟨h,hno⟩ := mem_lost.mp ht
  obtain ⟨hm,hc,hn⟩ := mem_allReps.mp h
  obtain ⟨j,hj⟩ : ∃ j, d.x j ∈ T := by
    by_contra hw
    apply hno
    refine ⟨T,?_,rfl,hn⟩
    intro t he
    refine ⟨hm t he,?_⟩
    rintro ⟨i,rfl⟩
    exact hw ⟨i,he⟩
  have hx := (Multiset.le_sum_of_mem hj).trans hn.le
  have hj' : j ≤ d.x j := d.increasing.id_le j
  obtain ⟨R,rfl⟩ := Multiset.exists_cons_of_mem hj
  by_cases hr : ∃ i, d.x i ∈ R
  · obtain ⟨i,hi⟩ := hr
    obtain ⟨U,rfl⟩ := Multiset.exists_cons_of_mem hi
    rcases le_total i j with hij|hji
    · exact d.repeated_pair hij hc hn
    · rw [Multiset.cons_swap (d.x j) (d.x i)] at hc hn ⊢
      exact d.repeated_pair hji hc hn
  have hu (t) (he : t ∈ R) : t ∈ d.kept := by
    refine ⟨hm t (Multiset.mem_cons_of_mem he),?_⟩
    rintro ⟨i,rfl⟩
    exact hr ⟨i,he⟩
  refine ⟨j,mem_range.mpr (by omega),?_⟩
  rw [partners,if_pos hx]
  by_cases he : R = 0
  · refine ⟨d.x j, mem_union_right _ (mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩),?_⟩
    rw [he, completions]
    exact mem_insert_self _ _
  obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero he
  obtain ⟨U,rfl⟩ := Multiset.exists_cons_of_mem ha
  refine ⟨a, mem_union_left _ (d.mem_blocked.mpr ?_), reconstruct hc hn⟩
  have han := Multiset.le_sum_of_mem (Multiset.mem_cons_of_mem (b := d.x j) ha)
  refine ⟨⟨hu a ha,han.trans hn.le⟩,?_⟩
  rintro ⟨y,hy,z,hz,hyz⟩
  apply hno
  refine ⟨y ::ₘ z ::ₘ U,?_,by simp,?_⟩
  · intro t ht'
    simp only [Multiset.mem_cons] at ht'
    rcases ht' with rfl|rfl|ht'
    · exact hy
    · exact hz
    · exact hu t (Multiset.mem_cons_of_mem ht')
  · simp only [Multiset.sum_cons] at hn ⊢
    omega

theorem lost_bound (k n : ℕ) :
    (lost A d.kept (k+3) n).card ≤
      (∑ j ∈ range (n+1), (d.partners j n).card) * (3*(n+2)^k) := by
  let U (j : ℕ) := (d.partners j n).biUnion (completions k n (d.x j))
  have hsub : lost A d.kept (k+3) n ⊆ (range (n+1)).biUnion U := by
    intro T ht
    obtain ⟨j,hj,a,ha,h⟩ := d.lost_code ht
    exact mem_biUnion.mpr ⟨j,hj,mem_biUnion.mpr ⟨a,ha,h⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro j _
  have hu : (U j).card ≤ ∑ a ∈ d.partners j n, (completions k n (d.x j) a).card :=
    card_biUnion_le
  refine hu.trans ?_
  have h := sum_le_sum (s := d.partners j n) (fun a _ => completion_bound k n (d.x j) a)
  rwa [sum_const,Nat.nsmul_eq_mul] at h

end Deletion
end RichBasis.Thinning
