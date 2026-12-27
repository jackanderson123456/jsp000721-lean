import RichBasis.Slots
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The central interval and the tail

At and around the target, use `k` independent multiples from the left
high interval. The low term selects the residue of the final high term.
Above the target the unrestricted tail supplies the final summand.
-/

namespace RichBasis.Block

open Finset

variable {k : ℕ} {b : Block k} {A : Set ℕ}

private theorem Fits.low_residue (fit : b.Fits A) {r : ℕ} (hr : r < b.M-1) :
    ∃ v ∈ A, b.s ≤ v ∧ v ≤ 2*b.M ∧ v % b.M = r := by
  have := b.sm
  have := b.pm
  by_cases h : r = b.s ∧ b.s ∈ A
  · exact ⟨b.s,h.2,le_rfl,by omega,(Nat.mod_eq_of_lt (by omega)).trans h.1.symm⟩
  have hv : (b.M+r) % b.M = r := by
    rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  have := b.pL; have := b.ly
  refine ⟨b.M+r,(fit.inside (by omega) (by omega)).mpr
    (.inl ⟨by omega,by omega,?_⟩),by omega,by omega,hv⟩
  exact fun he hs => h ⟨hv.symm.trans he,hs⟩

private theorem Fits.choose_low (fit : b.Fits A) (n : ℕ) :
    ∃ v ∈ A, b.s ≤ v ∧ v ≤ 2*b.M ∧
      ∀ u w, b.M ∣ u → u + v + w = n → (b.M ∣ w ∨ w % b.M = b.M-1-b.s) := by
  have ht := Nat.mod_lt n b.mpos
  have hm := b.sm
  obtain ⟨r,a,hr,ha,he⟩ : ∃ r a, r < b.M-1 ∧ (a=0 ∨ a=b.M-1-b.s) ∧ r+a=n%b.M := by
    by_cases h : n % b.M = b.M-1
    · exact ⟨b.s,b.M-1-b.s,by omega,Or.inr rfl,by omega⟩
    · exact ⟨n%b.M,0,by omega,Or.inl rfl,by omega⟩
  obtain ⟨v,hv,hs,hb,hrv⟩ := fit.low_residue hr
  refine ⟨v,hv,hs,hb,?_⟩
  intro u w hu hw
  have hu' : u+v ≡ r [MOD b.M] := by
    unfold Nat.ModEq
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hu, zero_add, Nat.mod_mod, hrv,
        Nat.mod_eq_of_lt (by omega : r < b.M)]
  have he' : u+v+w ≡ r+a [MOD b.M] := by
    unfold Nat.ModEq
    rw [hw,he,Nat.mod_mod]
  have hm' : w % b.M = a := Eq.trans (show w % b.M = a % b.M from hu'.add_left_cancel he')
    (Nat.mod_eq_of_lt (by omega : a < b.M))
  exact ha.imp (fun h => Nat.dvd_of_mod_eq_zero (hm'.trans h)) (hm'.trans ·)

theorem Fits.central (fit : b.Fits A) {n : ℕ}
    (hn : b.Y ≤ n + 3*b.D) (hn' : n ≤ b.Y + 4*b.D) :
    Many A k n b.s b.Q := by
  let x (i : Fin k) (j : Fin b.Q) := b.B + b.offset i j
  have hx (i : Fin k) (j : Fin b.Q) :
      b.B ≤ x i j ∧ x i j ≤ b.B+b.J ∧ b.M ∣ x i j :=
    ⟨Nat.le_add_right _ _, Nat.add_le_add_left (b.offset_range i j).2 b.B,
      dvd_add b.hb (dvd_mul_right _ _)⟩
  have hsp := b.sp; have hp := b.pL; have hl := b.lb; have hm := b.mpos
  apply Many.of_slots x
  · intro i j
    obtain ⟨h1,h2,h3⟩ := hx i j
    exact ⟨fit.left h1 h2 h3,by omega⟩
  · intro i j u v e
    exact b.offset_inj (Nat.add_left_cancel e)
  intro f
  let u := ∑ i, x i (f i)
  have hu : b.M ∣ u := dvd_sum (fun i _ => (hx i (f i)).2.2)
  have hu₁ : k*b.B ≤ u := by
    have := sum_le_sum (s := univ) (fun i _ => (hx i (f i)).1)
    simpa only [sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] using this
  have hu₂ : u ≤ k*b.B+b.D := by
    have h := sum_le_sum (s := univ) (fun i _ => (hx i (f i)).2.1)
    rw [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,Nat.mul_add] at h
    exact h.trans (Nat.add_le_add_left b.kj _)
  obtain ⟨v,hv,hsv,hbv,hres⟩ := fit.choose_low n
  have hy := b.yhigh
  rw [Nat.add_mul] at hy
  have := b.hh; have := b.md; have := b.jd; have := b.dpos
  let w := n - (u+v)
  have hw : b.B+32*b.D ≤ w := by unfold w; omega
  have hw' : w ≤ b.H := by unfold w; omega
  have e : u + v + w = n := by unfold w; omega
  refine ⟨v,w,⟨hv,hsv⟩,⟨fit.right hw hw' (hres u w hu e),by omega⟩, by omega, ?_, e⟩
  intro i j
  have := hx i j
  omega

private theorem Fits.multiple (fit : b.Fits A) {x : ℕ}
    (hx : b.M ≤ x) (hu : x ≤ 2*b.D) (hm : b.M ∣ x) : x ∈ A ∧ b.s ≤ x := by
  have := b.dl; have := b.pm; have := b.sp; have := b.hs
  refine ⟨fit.low (by omega) (by omega) ?_, by omega⟩
  unfold Good
  rw [Nat.mod_eq_zero_of_dvd hm]
  omega

theorem Fits.above (fit : b.Fits A) {n : ℕ}
    (hn : b.Y + 4*b.D ≤ n) (hn' : n ≤ C k * (b.Y+1)) :
    Many A k n b.s b.Q := by
  have hd := b.jd; have hm := b.md; have hmp := b.mpos
  apply Many.of_slots (fun i j => b.offset i j)
  · intro i j
    have h : b.offset i j ≤ b.J := (b.offset_range i j).2
    exact fit.multiple (Nat.le_mul_of_pos_right _ (by omega : 0 < label i j + 1))
      (by omega) (dvd_mul_right _ _)
  · exact fun _ _ _ _ e => b.offset_inj e
  intro f
  let u := ∑ i, b.offset i (f i)
  have hu : u ≤ b.D := by
    have h := sum_le_sum (s := univ)
      (fun i _ => show b.offset i (f i) ≤ b.J from (b.offset_range i (f i)).2)
    rw [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at h
    exact h.trans b.kj
  have hv : b.M ∣ b.J + b.M :=
    dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (dvd_refl _)
  let w := n - (u+(b.J+b.M))
  have := b.dl; have := b.ly; have := b.sp; have := b.pL
  have hw : b.Y < w := by unfold w; omega
  have he : u + (b.J+b.M) + w = n := by unfold w; omega
  refine ⟨b.J+b.M,w, fit.multiple (by omega) (by omega) hv,
    ⟨fit.tail hw (by omega), by omega⟩,by omega,?_,he⟩
  intro i j
  have h : b.offset i j ≤ b.J := (b.offset_range i j).2
  omega

end RichBasis.Block
