import RichBasis.Strict.Force
import RichBasis.Threshold.Tower

/-!
# Placing the set of special summands above the rounding scales
-/

namespace RichBasis.Strict

open Finset Threshold
noncomputable section
open scoped Classical


variable {h U D N R a k n H : ℕ} {A : Set ℕ} {C : Arc h}

/-- Feasibility for arbitrarily large cutoffs. D may vary from one stage to the next. -/
def Feasible (A : Set ℕ) (h : ℕ) : Prop :=
  ∀ W : ℕ, ∃ D U k H : ℕ, ∃ C : Arc h, 1 ≤ D ∧ W ≤ U ∧
    Tuning C (TestMode h) (span h D) U k H ∧ Bounded A h D U (U * tower U D h)

theorem fixed (S : Supply A h D N) (hd : 1 ≤ D) (hh : 2 ≤ h) : Feasible A h := by
  intro W
  obtain ⟨C⟩ := arc_exists h (by omega)
  obtain ⟨U,k,H,large,T⟩ := tune (by omega) C (TestMode h) (span h D) (W+N)
  exact ⟨D,U,k,H,C,hd,by omega,T,fun n hn t _ ht => S n (by omega) t ht⟩

theorem cap_start (h : ℕ) (hu : 1 ≤ U) (hd : 1 ≤ D) : U ≤ U*tower U D h :=
  Nat.le_mul_of_pos_right _ (hu.trans (low_tower hu hd h))

def costZ (h : ℕ) := h*((budget h (h-1)+1)*h+1)

theorem build (s : Bounded A h D N (U * tower U D h)) (hd : 1 ≤ D) (hh : 2 ≤ h)
    (pa : 0 < a) (ha : a ≤ U) (hn : N ≤ U) (hu : h+1 ≤ U) (ho : costZ h ≤ U) :
    ∃ B : Rig h, B.a = a ∧ B.q = tower U D ∧ (∀ z ∈ B.Z, z ∈ A) ∧
      h*(B.y+1) ≤ U * tower U D h := by
  have pu : 1 ≤ U := by omega
  let q := tower U D
  have mono := tower_mono pu hd
  have l := low_tower pu hd h
  have sm : q 0 ≤ q h := mono (Nat.zero_le _)
  have top : q h ≤ h*q h := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨Z,k,m,t,g⟩ := separated_set s hh (hn.trans (l.trans top))
    (cap_start h pu hd) (pu.trans (l.trans top)) hu (by rw [← start]; exact sm.trans top) (h-1)
  let B : Rig h := ⟨hh,a,Z,q,mono,pa,ha.trans (low_tower pu hd 0),k,fun _ v => (m _ v).2,t⟩
  refine ⟨B,rfl,rfl,fun _ v => (m _ v).1,?_⟩
  have yz : B.y ≤ h*q h + budget h (h-1)*(h*q h) :=
    Nat.add_le_add (ha.trans (l.trans top)) g
  calc
    _ ≤ h*((h*q h + budget h (h-1)*(h*q h))+q h) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add yz (pu.trans l))
    _ = costZ h * q h := by unfold costZ; ring
    _ ≤ _ := Nat.mul_le_mul_right _ ho

theorem gate_scale (B : Rig h) (hd : 1 ≤ D) (hu : 1 ≤ U) (eq : B.q = tower U D)
    (hn : B.q 0 ≤ n) (j : Job h k (TestMode h)) (cut : (B.screen.gate j).cutoff ≤ n) :
    ∃ t : ℕ, U ≤ t ∧ t ≤ U * tower U D h ∧ (B.screen.gate j).test.scale ≤ t ∧ t^D ≤ n := by
  rw [eq,start] at hn
  rcases j with ⟨_|⟨b,_|⟨i,s,r,u⟩⟩,w⟩
  · exact ⟨U,le_rfl,cap_start h hu hd,hu,hn⟩
  · exact ⟨U,le_rfl,cap_start h hu hd,hu,hn⟩
  · change B.q (i.val+1) ≤ n at cut
    rw [eq,raise_tower] at cut
    exact ⟨tower U D i.val,low_tower hu hd i.val,
      (tower_mono hu hd i.isLt.le).trans (Nat.le_mul_of_pos_left _ hu),
      by change B.q i.val ≤ _; rw [eq],cut⟩

private theorem scaled_bound {a b c : ℝ} {m t v : ℕ}
    (pb : 0 ≤ b) (pc : 0 ≤ c)
    (la : a ≤ U) (bc : b*c ≤ U) (ut : U ≤ t) (mt : m ≤ t) :
    a * ((U:ℝ) * b * (c * ↑(m*v))) ≤ ↑(t^4*v) := by
  have l : (U:ℝ) ≤ t := by exact_mod_cast ut
  push_cast
  calc
    _ = a * U * (b*c) * m * v := by ring
    _ ≤ (t:ℝ) * t * t * t * v := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul (mul_le_mul (la.trans l) l (by positivity) (by positivity))
          (bc.trans l) (by positivity) (by positivity))
        (Nat.cast_le.mpr mt) (by positivity) (by positivity)) (by positivity)
    _ = _ := by ring

theorem full_families (S : Bounded A h D N (U * tower U D h)) (B : Rig h) (eq : B.q = tower U D)
    (hd : 1 ≤ D) (nu : N ≤ U) (hu : h+1 ≤ U) (ru : h*(R+1) ≤ U)
    (T : Tuning C (TestMode h) (span h D) U k H) (hn : B.q 0 ≤ n)
    (j : Job h k (TestMode h)) :
    B.screen.Thick C (candidates A R h) (U:ℝ) n j := by
  have pu : 1 ≤ U := by omega
  have unn : U ≤ n := (low_tower pu hd 0).trans (by rw [← eq]; exact hn)
  intro cut
  obtain ⟨t,ut,tw,mt,tn⟩ := gate_scale B hd pu eq hn j cut
  have size := surplus S B.hh (nu.trans unn) tw tn (hu.trans ut) (ru.trans ut)
  exact (scaled_bound (by positivity) (cost_pos C.one).le
    T.lim T.fee ut mt).trans (Nat.cast_le.mpr size)

end
end RichBasis.Strict
