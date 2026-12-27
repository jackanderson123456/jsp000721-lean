import RichBasis.Wide.Lower
import RichBasis.Wide.Nonminimal

/-!
# Choosing the constants in the correct order

Choose the first gap bound before W. It controls the entire
construction outside a fine test. Then choose the repetition count
t after seeing the finer gap bound. This avoids a circular choice
of a coefficient.
-/

namespace RichBasis.Wide

open Finset Filter Powers
noncomputable section
variable {m : ℕ}

def amount (m c M : ℕ) := c * (rate m*M*2)^(m-1)
def bins (m n M : ℕ) := width m n / M

variable {n c M q : ℕ}

theorem afford (m n M : ℕ) : M*bins m n M ≤ width m n := Nat.mul_div_le _ _

theorem bins_ge (hp : 0 < M) (nq : rate m*M*q ≤ n) :
    q ≤ bins m n M := by
  rw [bins,width,Nat.le_div_iff_mul_le hp,Nat.le_div_iff_mul_le (rate_pos _)]
  rwa [show q*M*rate m = rate m*M*q by ring]

theorem scale_bound (hp : 0 < M) (big : 1 ≤ bins m n M) (c : ℕ) :
    c*n^(m-1) ≤ amount m c M * (bins m n M)^(m-1) := by
  have le : n ≤ rate m*M*2*bins m n M := by
    have h : width m n < (bins m n M+1)*M :=
      (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
    have g : n < (width m n+1)*rate m :=
      (Nat.div_lt_iff_lt_mul (rate_pos _)).mp (Nat.lt_succ_self _)
    have a := Nat.mul_le_mul_right M (show bins m n M+1 ≤ 2*bins m n M by omega)
    have b := Nat.mul_le_mul_right (rate m) (show width m n +1 ≤ 2*bins m n M*M by omega)
    exact g.le.trans (b.trans_eq (by ring))
  rw [amount,mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left le _)

namespace World
variable (w : World m)

def Funded (c : ℕ) : Prop :=
  amount m c w.M ≤ w.P.W ∧ amount m c w.R.fineGap ≤ w.P.t

theorem exists_funded (hm : 2 ≤ m) (hc : 0 < c) : ∃ w : World m, w.Funded c := by
  obtain ⟨M,mp,all⟩ := rotation_exists hm
  let W := amount m c M
  have hw : 1 ≤ W := by
    have p := rate_pos m
    change 0 < amount m c M
    unfold amount; positivity
  let S : Size m := ⟨hm,W,hw⟩
  obtain ⟨R⟩ := all S
  obtain ⟨nets⟩ := S.nets_exist
  let t := W + amount m c R.fineGap
  let P : Plan m := ⟨S,nets,t,Nat.le_add_right _ _⟩
  obtain ⟨v,ve,me,ge⟩ := realize P M mp R
  refine ⟨v,?_⟩
  rw [Funded,ge,me,ve]
  exact ⟨le_rfl,Nat.le_add_left _ _⟩

theorem nat_lower (h : w.Funded c) :
    ∀ᶠ n : ℕ in atTop, c*n^(m-1) ≤ (reps w.A (m+1) n).card := by
  apply ((w.s.windows 0).and ((eventually_ge_atTop (rate m*w.M*w.P.W)).and
    (eventually_ge_atTop (rate m*w.R.fineGap*1)))).mono
  rintro n ⟨⟨i,_,win⟩,many,fine⟩
  have big := bins_ge w.mp many
  have one : 1 ≤ bins m n w.M := w.P.hw.trans big
  have coarse := (scale_bound w.mp one c).trans (Nat.mul_le_mul_right _ h.1)
  have detailed := (scale_bound w.R.finePos (bins_ge w.R.finePos fine) c).trans
    (Nat.mul_le_mul_right _ h.2)
  rcases w.lower win (afford _ _ _) big (afford m n (w.fee i)) with a|a
  · exact coarse.trans a
  · unfold quantity fee at a
    split at a
    · exact coarse.trans a
    · exact detailed.trans a

theorem distinct (h : w.Funded c) (hc : 0 < c) : Distinct w.A (m+1) := by
  apply ((w.nat_lower h).and (eventually_gt_atTop 0)).mono
  rintro n ⟨le,hn⟩
  exact card_pos.mp ((show 0 < c*n^(m-1) by positivity).trans_le le)

end World

theorem arbitrary (hm : 2 ≤ m) {C : ℝ} (hc : 0 < C) :
    ∃ w : World m, Distinct w.A (m+1) ∧
      ∀ᶠ n : ℕ in atTop, C * (n:ℝ)^(m-1) ≤ ((reps w.A (m+1) n).card : ℝ) := by
  obtain ⟨c,e⟩ := exists_nat_gt C
  have pc : 0 < c := by exact_mod_cast hc.trans e
  obtain ⟨w,h⟩ := World.exists_funded hm pc
  refine ⟨w,w.distinct h pc,(w.nat_lower h).mono ?_⟩
  intro n hn
  exact (mul_le_mul_of_nonneg_right e.le (by positivity : 0 ≤ (n:ℝ)^(m-1))).trans
    (by exact_mod_cast hn)

end
end RichBasis.Wide
