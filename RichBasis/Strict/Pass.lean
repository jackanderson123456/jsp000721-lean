import RichBasis.Strict.Setup

/-!
# One screen preserving representations by distinct summands
-/

namespace RichBasis.Strict

open Finset Threshold
noncomputable section
open scoped Classical

variable {h U D N R a k n H p : ℕ} {A : Set ℕ} {C : Arc h}

theorem finite_pass (S : Bounded A h D N (U * tower U D h)) (B : Rig h) (eq : B.q = tower U D)
    (hd : 1 ≤ D) (nu : N ≤ U) (hu : h+1 ≤ U) (ru : h*(R+1) ≤ U)
    (T : Tuning C (TestMode h) (span h D) U k H) :
    ∃ p : ℕ, ∃ _hp : NeZero p, ∃ f : Job h k (TestMode h) → ZMod p,
      ∀ n, B.q 0 < n → n < U^(span h D) → n ≠ B.y →
        ∃ x ∈ candidates A R h n, ∀ i, B.screen.allowed C f (x i) := by
  let V := (range (U^(span h D))).filter fun n => B.q 0 < n ∧ n ≠ B.y
  have small : V.card ≤ U^(span h D) :=
    (card_le_card (filter_subset _ _)).trans (by rw [card_range])
  have pu : 1 ≤ U := by omega
  have large (n) (hn : n ∈ V) : B.q 0 ≤ n := (mem_filter.mp hn).2.1.le
  have ne (n) (hn : n ∈ V) : (candidates A R h n).Nonempty := by
    have l := large n hn
    rw [eq] at l
    exact get_cand S B.hh (nu.trans ((low_tower pu hd 0).trans l))
      (cap_start h pu hd) (by rwa [start] at l) hu ru
  obtain ⟨p,hp,f,g⟩ := Screen.select (D := B.screen) (C := C) T.pos
    (by exact_mod_cast pu : (1:ℝ) ≤ U) (fun n _ => cand_sum A R h n)
    (fun _ hn => (mem_filter.mp hn).2.2) ne
    (fun n hn => full_families S B eq hd nu hu ru T (large n hn))
    (T.rare _ small) (T.often _ small)
  exact ⟨p,hp,f,fun n l r ny => g n (mem_filter.mpr ⟨mem_range.mpr r,l,ny⟩)⟩

theorem tail_pass (S : Bounded A h D N (U * tower U D h)) (B : Rig h)
    (hd : 1 ≤ D) (nu : N ≤ U) (hu : h+1 ≤ U) (by' : h*(B.y+1) ≤ U * tower U D h)
    (yn : U^(span h D) ≤ n) :
    (candidates A B.y h n).Nonempty := by
  rw [span_power] at yn
  have pu : 1 ≤ U := by omega
  have l : U ≤ U * tower U D h := Nat.le_mul_of_pos_right _ (pu.trans (low_tower pu hd h))
  have m := Nat.le_self_pow (by omega : D ≠ 0) (U * tower U D h)
  exact get_cand S B.hh (nu.trans (l.trans (m.trans yn))) le_rfl yn (hu.trans l) by'

theorem pass (F : Feasible A h) (hh : 2 ≤ h)
    (pa : 0 < a) (R L : ℕ) :
    ∃ B : Rig h, B.a = a ∧ (∀ z ∈ B.Z, z ∈ A) ∧ R ≤ B.q 0 ∧ L ≤ B.q 0 ∧
      ∃ C : Arc h, ∃ k p : ℕ, ∃ _hp : NeZero p, ∃ f : Job h k (TestMode h) → ZMod p,
        ∀ n, B.q 0 < n → n ≠ B.y →
          ∃ x ∈ candidates A R h n, ∀ i, B.retains C f (x i) := by
  obtain ⟨D,U,k,H,C,hd,large,T,S⟩ := F
    (a + R + L + (h+1) + h*(R+1) + costZ h)
  have pu : 1 ≤ U := by omega
  have hu : h+1 ≤ U := by omega
  obtain ⟨B,ba,eq,hz,hy⟩ := build S hd hh pa (by omega) le_rfl hu (by omega)
  obtain ⟨p,hp,f,g⟩ := finite_pass (R := R) S B eq hd le_rfl hu (by omega) T
  have uq : U ≤ B.q 0 := by rw [eq]; exact low_tower pu hd 0
  refine ⟨B,ba,hz,by omega,by omega,C,k,p,hp,f,fun n hn ne => ?_⟩
  rcases lt_or_ge n (U^span h D) with sm|big
  · obtain ⟨x,hx,u⟩ := g n hn sm ne
    exact ⟨x,hx,fun i => .inr (.inr (.inr (u i)))⟩
  · obtain ⟨x,hx⟩ := tail_pass S B hd le_rfl hu hy big
    obtain ⟨m,t⟩ := mem_cand.mp hx
    have ry : R ≤ B.y := (show R ≤ B.q 0 by omega).trans (B.lower_y.le)
    exact ⟨x,mem_cand.mpr ⟨fun i => ⟨(m i).1,ry.trans_lt (m i).2⟩,t⟩,
      fun i => .inr (.inr (.inl (m i).2))⟩

end
end RichBasis.Strict
