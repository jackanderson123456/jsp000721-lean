import RichBasis.Wide.Gaps

/-!
# Simultaneous control of any finite prefix

No equidistribution theorem is required. Refining an interval for
the angular frequency at one new position costs only a fixed
multiple of the reciprocal of that position.
-/

namespace RichBasis.Wide

open Finset Filter Powers
noncomputable section
variable {m : ℕ}

variable {L e a b : ℝ}

theorem refine_interval (hl : 0 < L) (he : 0 < e)
    {x : ℕ} (xp : 0 < x) (room : L+e ≤ (b-a)*x) (t : ℝ) :
    ∃ c d : ℝ, a ≤ c ∧ d ≤ b ∧ e ≤ (d-c)*x ∧
      ∀ z, c ≤ z → z ≤ d → Near L (wave z x) t e := by
  have pos : (0:ℝ) < x := by exact_mod_cast xp
  obtain ⟨v,low,hi,f⟩ := Near.lift_between hl t (a*x)
  refine ⟨v/x,(v+e)/x,(le_div_iff₀ pos).mpr low,(div_le_iff₀ pos).mpr (by linarith),?_,?_⟩
  · rw [sub_mul,div_mul_cancel₀ _ pos.ne',div_mul_cancel₀ _ pos.ne']
    linarith
  · intro z lo up
    have u := (div_le_iff₀ pos).mp lo
    have w := (le_div_iff₀ pos).mp up
    have h : Near L (wave z x) v e := Near.of_bounds (by unfold wave; linarith) w
    simpa using h.trans f.symm

/-- A lacunary sequence in prescribed congruence classes. -/
structure Rapid (m : ℕ) (a b e : ℝ) (R Z : ℕ) (g : ℕ → Label m) where
  val : ℕ → ℕ
  tag : ∀ i, Powers.tag m (val i) = g i
  big : ∀ i, Z < val i
  gap : ∀ i j, i < j → R*val i < val j
  inc : StrictMono val
  realize : ∀ (t : ℕ → ℝ) (i : ℕ), ∃ θ, a ≤ θ ∧ θ ≤ b ∧
    ∀ j ≤ i, Near (turn m) (wave θ (val j)) (t j) e

theorem rapid_exists (hm : 2 ≤ m) (ab : a < b) (he : 0 < e)
    (R Z : ℕ) (g : ℕ → Label m) : Nonempty (Rapid m a b e R Z g) := by
  obtain ⟨Y,hY⟩ := exists_nat_gt ((turn m+e)/(b-a))
  obtain ⟨K,hK⟩ := exists_nat_gt ((turn m+e)/e)
  let x : ℕ → ℕ := Nat.rec (point (g 0) (Z+Y) 0)
    (fun j u => point (g (j+1)) ((R+K+1)*u) 0)
  have init : Z+Y < x 0 := (point_first _ _).1
  have step (j) : (R+K+1)*x j < x (j+1) := (point_first _ _).1
  have inc : StrictMono x := by
    apply strictMono_nat_of_lt_succ
    intro j
    have h := step j
    rw [Nat.succ_mul] at h
    omega
  have big (j) : Z < x j := by have := inc.monotone (Nat.zero_le j); omega
  have gap (i j) (h : i < j) : (R+K+1)*x i < x j :=
    (step i).trans_le (inc.monotone h)
  refine ⟨⟨x,?_,big,?_,inc,?_⟩⟩
  · rintro (_|j) <;> exact point_tag _ _ _
  · intro i j h
    exact (Nat.mul_le_mul_right _ (by omega)).trans_lt (gap i j h)
  intro t i
  have intervals (j : ℕ) :
      ∃ c d : ℝ, a ≤ c ∧ d ≤ b ∧ e ≤ (d-c)*(Nat.cast (x j) : ℝ) ∧
        ∀ θ, c ≤ θ → θ ≤ d → ∀ l ≤ j, Near (turn m) (wave θ (x l)) (t l) e := by
    induction j with
    | zero =>
      have p := sub_pos.mpr ab
      have h1 := (div_lt_iff₀ p).mp hY
      have h2 : (Y:ℝ) ≤ (Nat.cast (x 0) : ℝ) := by exact_mod_cast (show Y ≤ x 0 by omega)
      have room : turn m+e ≤ (b-a)*(Nat.cast (x 0) : ℝ) := by
        linarith [mul_le_mul_of_nonneg_left h2 p.le]
      obtain ⟨c,d,l,u,w,r⟩ := refine_interval (turn_pos hm) he (by omega) room (t 0)
      refine ⟨c,d,l,u,w,fun θ lo hi j hj => ?_⟩
      rw [Nat.eq_zero_of_le_zero hj]
      exact r θ lo hi
    | succ j ih =>
      obtain ⟨c,d,l,u,w,r⟩ := ih
      have xp : (0:ℝ) < (Nat.cast (x j) : ℝ) := by exact_mod_cast (show 0 < x j by have := big j; omega)
      have pos : 0 < d-c := pos_of_mul_pos_left (he.trans_le w) xp.le
      have h1 := (div_lt_iff₀ he).mp hK
      have h2 : (K:ℝ)*(Nat.cast (x j) : ℝ) ≤ (Nat.cast (x (j+1)) : ℝ) := by
        exact_mod_cast (Nat.mul_le_mul_right (x j) (show K ≤ R+K+1 by omega)).trans (step j).le
      have room : turn m + e ≤ (d-c)*(Nat.cast (x (j+1)) : ℝ) := by
        linarith only [h1,mul_le_mul_of_nonneg_left h2 pos.le,
          mul_le_mul_of_nonneg_left w (Nat.cast_nonneg K)]
      obtain ⟨c',d',l',u',w',r'⟩ := refine_interval (turn_pos hm) he
        (by have := big (j+1); omega) room (t (j+1))
      refine ⟨c',d',l.trans l',u'.trans u,w',fun θ lo hi k hk => ?_⟩
      rcases lt_or_eq_of_le hk with lt|eq
      · exact r θ (l'.trans lo) (hi.trans u') k (Nat.le_of_lt_succ lt)
      · subst k; exact r' θ lo hi
  obtain ⟨c,d,l,u,w,r⟩ := intervals i
  have cd := pos_of_mul_pos_left (he.trans_le w) (Nat.cast_nonneg _)
  have le := (sub_pos.mp cd).le
  exact ⟨c,l,le.trans u,r c le_rfl le⟩

end
end RichBasis.Wide
