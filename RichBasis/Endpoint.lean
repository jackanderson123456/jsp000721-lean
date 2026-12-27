import RichBasis.Multisets
import Mathlib.Algebra.Order.BigOperators.Group.Multiset

/-!
# The critical power for the cofinite subbasis property

At a positive constant times n^(h-2) one can delete infinitely many
elements and retain a basis. This is an obstruction to the *cofinite*
property. It does not assert existence of a minimal subbasis.
-/

namespace RichBasis

open Filter Finset Asymptotics

namespace Thinning

private theorem total_cost {m R : ℕ} {u : ℕ → ℕ}
    (h : ∀ j, weight m j * u j ≤ R) (N : ℕ) :
    m * (∑ j ∈ range N, u j) ≤ R := by
  have aux (t : ℕ) : m * (t+1) * (∑ j ∈ range t, u j) ≤ t * R := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ]
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < t+1)
      calc
        _ = (t+2)*(m*(t+1)*(∑ j ∈ range t, u j)) + weight m t * u t := by
          unfold weight
          ring
        _ ≤ (t+2)*(t*R) + R := Nat.add_le_add (Nat.mul_le_mul_left _ ih) (h t)
        _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ (show 0 < N+1 by omega)
  rw [← mul_assoc, mul_comm (N+1) m]
  exact (aux N).trans (Nat.mul_le_mul_right R (by omega))

theorem Deletion.threshold {A : Set ℕ} {m : ℕ} (d : Deletion A m) (k n : ℕ) :
    m * (lost A d.kept (k+3) n).card ≤ 9 * (n+2)^(k+1) := by
  have hc := total_cost (u := fun j => (d.partners j n).card)
    (fun j => d.partner_bound j n) (n+1)
  have hc' : m * (∑ j ∈ range (n+1), (d.partners j n).card) ≤ 3*(n+2) :=
    hc.trans (by omega)
  calc
    _ ≤ m * ((∑ j ∈ range (n+1), (d.partners j n).card) * (3*(n+2)^k)) :=
      Nat.mul_le_mul_left _ (d.lost_bound k n)
    _ = m * (∑ j ∈ range (n+1), (d.partners j n).card) * (3*(n+2)^k) := by ring
    _ ≤ 3*(n+2) * (3*(n+2)^k) := Nat.mul_le_mul_right _ hc'
    _ = _ := by ring

end Thinning

open Thinning

/-- One infinite deletion, simultaneous for all orders, targets and
subfamilies. At least one length in the indicated family survives.
The retained representation need not itself be in that family. -/
theorem simultaneous_deletion {A : Set ℕ} (ha : A.Infinite) {m : ℕ} (hm : 1 ≤ m) :
    ∃ B ⊆ A, (A \ B).Infinite ∧ ∀ h : ℕ, 3 ≤ h → ∀ n : ℕ,
      ∀ S ⊆ allReps A h n, 9*(n+2)^(h-2) < m * S.card →
        ∃ T ∈ S, ∃ U : Multiset ℕ, (∀ x ∈ U, x ∈ B) ∧ U.card = T.card ∧ U.sum = n := by
  obtain ⟨d⟩ := Deletion.exists_deletion ha hm
  refine ⟨d.kept,d.sub,d.unbounded_diff,?_⟩
  intro h hh n S hS hn
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, h = k+3 := ⟨h-3,by omega⟩
  by_contra he
  have hsub : S ⊆ lost A d.kept (k+3) n := by
    intro T ht
    exact mem_lost.mpr ⟨hS ht,fun hr => he ⟨T,ht,hr⟩⟩
  exact (not_lt.mpr ((Nat.mul_le_mul_left m (card_le_card hsub)).trans (d.threshold k n))) hn

theorem Basis.infinite {A : Set ℕ} {h : ℕ} (ha : Basis A h) : A.Infinite := by
  intro hf
  obtain ⟨K,hK⟩ := hf.bddAbove
  obtain ⟨n,⟨T,hm,hc,he⟩,hn⟩ := (ha.and (eventually_gt_atTop (h*K))).exists
  have hu := Multiset.sum_le_card_nsmul T K (fun x hx => hK (hm x hx))
  rw [he,Nat.nsmul_eq_mul] at hu
  exact (not_le.mpr hn) (hu.trans (Nat.mul_le_mul_right K hc))

/-- A critical-sized family for each large n guarantees an infinite
deletion preserving at least one length from each such family eventually. -/
theorem critical_family {A : Set ℕ} {h : ℕ} (hh : 3 ≤ h) {c : ℝ} (hc : 0 < c)
    (S : ℕ → Finset (Multiset ℕ)) (hS : ∀ n, S n ⊆ allReps A h n)
    (hr : ∀ᶠ n : ℕ in atTop, c * (n : ℝ)^(h-2) ≤ ((S n).card : ℝ)) :
    ∃ B ⊆ A, (A \ B).Infinite ∧ ∀ᶠ n : ℕ in atTop,
      ∃ T ∈ S n, ∃ U : Multiset ℕ, (∀ x ∈ U, x ∈ B) ∧ U.card = T.card ∧ U.sum = n := by
  have hd : Basis A h := by
    apply (hr.and (eventually_gt_atTop 0)).mono
    rintro n ⟨hn,hp⟩
    have ht : (0 : ℝ) < ((S n).card : ℝ) := lt_of_lt_of_le (by positivity) hn
    obtain ⟨T,hT⟩ := card_pos.mp (show 0 < (S n).card by exact_mod_cast ht)
    exact ⟨T,mem_allReps.mp (hS n hT)⟩
  obtain ⟨m,hm⟩ := exists_nat_gt (9*(3 : ℝ)^(h-2)/c)
  have hm' : 0 < (m : ℝ) := lt_trans (by positivity) hm
  obtain ⟨B,hb,hu,hg⟩ := simultaneous_deletion hd.infinite
    (show 1 ≤ m by exact_mod_cast hm')
  refine ⟨B,hb,hu,?_⟩
  apply (hr.and (eventually_gt_atTop 0)).mono
  rintro n ⟨hn,hp⟩
  apply hg h hh n (S n) (hS n)
  have hp' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n from hp)
  have ht : 9*((n : ℝ)+2)^(h-2) < (m : ℝ) * (S n).card := by
    calc
      _ ≤ 9*(3*(n : ℝ))^(h-2) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = 9*3^(h-2)*(n : ℝ)^(h-2) := by rw [mul_pow, mul_assoc]
      _ < ((m : ℝ)*c)*(n : ℝ)^(h-2) :=
        mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp hm) (by positivity)
      _ = (m : ℝ)*(c*(n : ℝ)^(h-2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hn hm'.le
  exact_mod_cast ht

/-- At a fixed positive multiple of the critical power, even counting all
multisets of at most h elements, infinitely many elements may be deleted. -/
theorem critical {A : Set ℕ} {h : ℕ} (hh : 3 ≤ h) {c : ℝ} (hc : 0 < c)
    (hr : ∀ᶠ n : ℕ in atTop, c * (n : ℝ)^(h-2) ≤ ((allReps A h n).card : ℝ)) :
    ∃ B ⊆ A, (A \ B).Infinite ∧ Basis B h := by
  obtain ⟨B,hb,hi,hs⟩ := critical_family (A := A) hh hc (allReps A h) (fun _ => fun _ h => h) hr
  refine ⟨B,hb,hi,?_⟩
  apply hs.mono
  rintro n ⟨T,ht,U,hu,hc',hn⟩
  exact ⟨U,hu,hc'.le.trans (mem_allReps.mp ht).2.1,hn⟩

theorem critical_distinct {A : Set ℕ} {h : ℕ} (hh : 3 ≤ h) {c : ℝ} (hc : 0 < c)
    (hr : ∀ᶠ n : ℕ in atTop, c * (n : ℝ)^(h-2) ≤ ((reps A h n).card : ℝ)) :
    ∃ B ⊆ A, (A \ B).Infinite ∧ Exact B h := by
  let S := fun n => (reps A h n).image Finset.val
  have hS (n) : S n ⊆ allReps A h n := by
    intro T ht
    obtain ⟨V,hv,rfl⟩ := mem_image.mp ht
    obtain ⟨hcard,hm,hs⟩ := mem_reps.mp hv
    exact mem_allReps.mpr ⟨hm,hcard.le,(Finset.sum_val _).trans hs⟩
  have hcS (n) : (S n).card = (reps A h n).card :=
    card_image_of_injective _ Finset.val_injective
  obtain ⟨B,hb,hi,hs⟩ := critical_family hh hc S hS (by simpa only [hcS] using hr)
  refine ⟨B,hb,hi,?_⟩
  apply hs.mono
  rintro n ⟨T,ht,U,hu,hc',hn⟩
  obtain ⟨V,hv,rfl⟩ := mem_image.mp ht
  exact ⟨U,hu,hc'.trans (mem_reps.mp hv).1,hn⟩

/-- The normalized total count for any such example has lower limit zero. -/
theorem Robust.dips {A : Set ℕ} {h : ℕ} (ha : Robust A h) (hh : 3 ≤ h)
    {c : ℝ} (hc : 0 < c) :
    ∃ᶠ n : ℕ in atTop, ((allReps A h n).card : ℝ) < c * (n : ℝ)^(h-2) := by
  intro he
  obtain ⟨B,hb,hi,hx⟩ := critical (A := A) hh hc
    (he.mono fun _ hn => le_of_not_gt hn)
  exact hi (ha.necessary B hb hx)

/-- The lower result and its sharpness for cofinite subbases, for one
and the same set. The lower bound counts sets, the dips count multisets. -/
theorem sharp_cofinite (h : ℕ) (hh : 3 ≤ h) {f : ℕ → ℝ}
    (hf : f =o[atTop] (fun n : ℕ => (n : ℝ)^(h-2))) :
    ∃ A : Set ℕ, Robust A h ∧
      (∀ B : Set ℕ, (A \ B).Finite → ∀ c : ℝ,
        ∀ᶠ n : ℕ in atTop, c * |f n| ≤ ((reps B h n).card : ℝ)) ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ᶠ n : ℕ in atTop, ((allReps A h n).card : ℝ) < ε * (n : ℝ)^(h-2)) := by
  obtain ⟨A,ha,hr⟩ := subcritical h hh hf
  exact ⟨A,ha,hr,fun _ he => ha.dips hh he⟩

end RichBasis
