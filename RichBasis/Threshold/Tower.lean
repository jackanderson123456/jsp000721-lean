import RichBasis.Threshold.Frame
import RichBasis.Threshold.Supply
import RichBasis.Threshold.Tuning

/-!
# Scales and the forcing frame

A single large parameter U controls the whole construction.
At a mixed gate, n is already large compared to the scale used for
rounding, so its larger supply absorbs the cost of rounding.
-/

namespace RichBasis.Threshold

open Finset ComplexConjugate
noncomputable section

open scoped Classical

variable {h U D N R a k n H : ℕ} {A : Set ℕ} {C : Arc h}

def tower (U D i : ℕ) := U^(D^(i+1))
def span (h D : ℕ) := (D^(h+1)+1)*D
def overhead (h : ℕ) := h*(h*((h+1)*h)+1)

theorem start : tower U D 0 = U^D := by simp [tower]

theorem raise_tower (i : ℕ) : tower U D (i+1) = (tower U D i)^D := by
  rw [tower,tower,pow_succ D (i+1),pow_mul]

theorem tower_mono (hu : 1 ≤ U) (hd : 1 ≤ D) : Monotone (tower U D) := by
  intro i j ij
  exact Nat.pow_le_pow_right hu (Nat.pow_le_pow_right hd (by omega : i+1 ≤ j+1))

theorem low_tower (hu : 1 ≤ U) (hd : 1 ≤ D) (i : ℕ) : U ≤ tower U D i :=
  (Nat.le_self_pow (by omega : D ≠ 0) U).trans (by rw [← start]; exact tower_mono hu hd (Nat.zero_le i))

theorem span_power : U^(span h D) = (U * tower U D h)^D := by
  rw [span,pow_mul,pow_succ',tower]

theorem large_frame (s : Supply A h D N) (hd : 1 ≤ D) (hh : 2 ≤ h)
    (pa : 0 < a) (ha : a ≤ U) (hn : N ≤ U) (hu : h+1 ≤ U) (ho : overhead h ≤ U) :
    ∃ B : Frame h, B.a = a ∧ B.q = tower U D ∧ B.z ∈ A ∧
      h*(B.y+1) ≤ U * tower U D h := by
  have pu : 1 ≤ U := by omega
  let q := tower U D
  have mono := tower_mono pu hd
  have l := low_tower pu hd h
  have sm : q 0 ≤ q h := mono (Nat.zero_le _)
  have top : q h ≤ h*q h := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨z,hz,hlo,hhi⟩ := s.exists_large hh (hn.trans (l.trans top))
    (by rw [← start]; exact sm.trans top) hu (pu.trans (l.trans top))
  let B : Frame h := ⟨hh,a,z,q,mono,pa,ha.trans (low_tower pu hd 0),hlo⟩
  refine ⟨B,rfl,rfl,hz,?_⟩
  have yz : B.y ≤ h*z := by
    have az : a ≤ z := ha.trans (l.trans (top.trans hlo.le))
    change a + (h-1)*z ≤ _
    rw [show h*z = z + (h-1)*z by
      rw [add_comm,← Nat.succ_mul,show (h-1).succ = h by omega]]
    omega
  calc
    _ ≤ h*(h*((h+1)*(h*q h))+1) := Nat.mul_le_mul_left _
      (Nat.add_le_add_right (yz.trans (Nat.mul_le_mul_left _ hhi)) _)
    _ ≤ h*(h*((h+1)*(h*q h))+q h) := Nat.mul_le_mul_left _
      (Nat.add_le_add_left (pu.trans l) _)
    _ = overhead h * q h := by unfold overhead; ring
    _ ≤ _ := Nat.mul_le_mul_right _ ho

theorem gate_scale (B : Frame h) (hd : 1 ≤ D) (hu : 1 ≤ U) (eq : B.q = tower U D)
    (hn : B.q 0 ≤ n) (j : Job h k (Mode h)) (cut : (B.screen.gate j).cutoff ≤ n) :
    ∃ t : ℕ, U ≤ t ∧ (B.screen.gate j).test.scale ≤ t ∧ t^D ≤ n := by
  rw [eq,start] at hn
  rcases j with ⟨_|⟨b,_|⟨i,s,r,u⟩⟩,w⟩
  · exact ⟨U,le_rfl,hu,hn⟩
  · exact ⟨U,le_rfl,hu,hn⟩
  · change B.q (i.val+1) ≤ n at cut
    rw [eq,raise_tower] at cut
    exact ⟨tower U D i.val,low_tower hu hd i.val,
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

theorem full_families (S : Supply A h D N) (B : Frame h) (eq : B.q = tower U D)
    (hd : 1 ≤ D) (nu : N ≤ U) (hu : h+1 ≤ U) (ru : h*(R+1) ≤ U)
    (T : Tuning C (Mode h) (span h D) U k H) (hn : B.q 0 ≤ n)
    (j : Job h k (Mode h)) :
    B.screen.Thick C (fresh A R h) (U:ℝ) n j := by
  have pu : 1 ≤ U := by omega
  have unn : U ≤ n := (low_tower pu hd 0).trans (by rw [← eq]; exact hn)
  intro cut
  obtain ⟨t,ut,mt,tn⟩ := gate_scale B hd pu eq hn j cut
  have size := S.many B.hh (nu.trans unn) tn (hu.trans ut) (ru.trans ut)
  exact (scaled_bound (by positivity) (cost_pos C.one).le
    T.lim T.fee ut mt).trans (Nat.cast_le.mpr size)

end
end RichBasis.Threshold
