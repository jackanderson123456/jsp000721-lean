import RichBasis.Rising.Iterated

/-!
# A quantitative lower bound for a single critical example
-/

namespace RichBasis.Rising

open Finset Filter Powers
open Wide hiding World Layout Plan Block
open Wide.Size
open scoped Classical
noncomputable section
variable {m : ℕ}

open Design

namespace Site
variable (w : Site m)
variable {i j k v : ℕ}

open Real

theorem quantitative (h : w.controlled) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * (n:ℝ)^(m-1) * (log (log n) / log (log (log n))) ≤
        ((reps w.world.A (m+1) n).card : ℝ) := by
  let M := w.R.fineGap
  have mp : 0 < M := w.R.finePos
  let K := amount m 1 M
  have p : 0 < K := by
    unfold K amount
    have := rate_pos m
    positivity
  have p' : 0 < (K:ℝ) := by exact_mod_cast p
  refine ⟨1/(900*K),by positivity,?_⟩
  obtain ⟨J,s⟩ := eventually_atTop.mp
    ((w.next_scale h).and (w.supply_rate.and (enough_bins w.s M mp)))
  apply ((w.s.windows J).and logs_large).mono
  rintro n ⟨⟨i,r,g⟩,np,z⟩
  obtain ⟨a,⟨t,tp,b,d,f⟩,q⟩ := s i r
  have l := b.trans (q _ g)
  have grow := growth_factor np z tp (g.2.le.trans a) d
  have y : 1 ≤ bins m n M := by omega
  have scale : (n:ℝ)^(m-1) ≤ K * (bins m n M : ℝ)^(m-1) := by
    have f' : n^(m-1) ≤ K*(bins m n M)^(m-1) := by
      simpa only [one_mul] using scale_bound mp y 1
    exact_mod_cast f'
  have count : (t:ℝ) * (bins m n M : ℝ)^(m-1) ≤ ((reps w.world.A (m+1) n).card : ℝ) := by
    have e : t * (bins m n M)^(m-1) ≤ (reps w.world.A (m+1) n).card :=
      w.world.lower f g (afford m n M) l
    exact_mod_cast e
  calc
    _ ≤ 1/(900*(K:ℝ)) * (n:ℝ)^(m-1) * (900*t) :=
      mul_le_mul_of_nonneg_left grow (by positivity)
    _ ≤ 1/(900*(K:ℝ)) * (K * (bins m n M : ℝ)^(m-1)) * (900*t) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left scale (by positivity)) (by positivity)
    _ = (t:ℝ) * (bins m n M : ℝ)^(m-1) := by field_simp
    _ ≤ _ := count

end Site

end
end RichBasis.Rising
