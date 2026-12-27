import RichBasis.Wide.Gaps

/-!
# Choosing the two progression steps

The first choice of M is uniform in the size of every block.
The step d may depend on W. All desired properties hold on one
nondegenerate interval of frequencies.
-/

namespace RichBasis.Wide

open Finset Filter Powers
noncomputable section
variable {m : ℕ}

namespace Size

variable (S : Size m)

theorem drift_small : S.drift ≤ S.step/2 := by
  have p := S.kpos
  have e := S.drift_ok (j := 1) (by omega)
  rw [Nat.cast_one,one_mul,tol] at e
  linarith [S.spos]

private theorem build {J M : ℕ} (pj : (0:ℝ) < J)
    (hj : turn m + 1 < J * slit m (wide m))
    (base : ∀ θ s r, turn m/(J:ℝ) ≤ s → s ≤ r →
      Near (turn m) (wave θ (period m)) s 0 → Dense m M θ r) :
    Nonempty (Rotation m M S) := by
  let r := slit m (S.step/10)
  have rs : 0 < r := slit_pos (by linarith [S.spos]) _
  have sml : S.step/10 ≤ 1 := by linarith [S.s_small,wide_le m]
  have ru : r ≤ 1 := slit_small _ _ (by linarith [S.spos]) sml
  obtain ⟨B,hB⟩ := exists_nat_gt (S.step/r)
  have bp : (0:ℝ) < B := (div_pos S.spos rs).trans hB
  have stepBound := (div_lt_iff₀ rs).mp hB
  let d := period m * J * B
  have pQ : (0:ℝ) < period m := by exact_mod_cast period_pos _
  have pd : (0:ℝ) < d := by unfold d; push_cast; positivity
  have codeD : code m d = 0 := by
    unfold d
    rw [Nat.mul_assoc,code_mul_period]
  let a := (B*turn m + S.step - S.drift)/d
  let b := (B*turn m + S.step)/d
  obtain ⟨N,pN,prop⟩ := progression S.hm (period m * J) (code_mul_period _ _)
    (show 0 < S.step/2 / (B:ℝ) from div_pos (by linarith [S.spos]) bp)
  have span (θ) (t : a ≤ θ) (u : θ ≤ b) :
      B*turn m + S.step - S.drift ≤ wave θ d ∧ wave θ d ≤ B*turn m + S.step :=
    ⟨(div_le_iff₀ pd).mp t,(le_div_iff₀ pd).mp u⟩
  have fineStep (θ) (t : a ≤ θ) (u : θ ≤ b) :
      S.step/2 / (B:ℝ) ≤ wave θ (period m*J) - turn m ∧
      wave θ (period m*J) - turn m ≤ r := by
    obtain ⟨lo,hi⟩ := span θ t u
    unfold d at lo hi
    rw [wave_mul] at lo hi
    constructor
    · rw [div_le_iff₀ bp]; linarith [S.drift_small]
    · apply le_of_mul_le_mul_left _ bp
      linarith
  refine ⟨⟨d,by exact_mod_cast pd,codeD,N,pN,a,b,
    (div_lt_div_iff_of_pos_right pd).mpr (by linarith [S.dpos]),?_,?_,?_⟩⟩
  · intro θ t u
    obtain ⟨lo,hi⟩ := span θ t u
    refine ⟨B,?_,?_⟩ <;> push_cast <;> linarith [S.dpos]
  · intro θ t u
    obtain ⟨lo,hi⟩ := fineStep θ t u
    rw [wave_mul] at lo hi
    have h : 0 < S.step/2/(B:ℝ) := div_pos (by linarith [S.spos]) bp
    refine base θ (wave θ (period m)) _ ?_ ?_ (Near.same _ _)
    · rw [div_le_iff₀ pj]; linarith
    · apply le_of_mul_le_mul_left _ pj
      linarith
  · intro θ t u
    obtain ⟨lo,hi⟩ := fineStep θ t u
    apply prop θ _ _ lo hi
    refine ⟨1,?_,?_⟩ <;> simp

end Size

/-- This order of quantification is crucial at the endpoint. -/
theorem rotation_exists (hm : 2 ≤ m) :
    ∃ M : ℕ, 0 < M ∧ ∀ S : Size m, Nonempty (Rotation m M S) := by
  have h := turn_pos hm
  have p := slit_pos (wide_pos m) m
  obtain ⟨J,hJ⟩ := exists_nat_gt ((turn m+1)/slit m (wide m))
  have jp : (0:ℝ) < J := (div_pos (by linarith) p).trans hJ
  have lo := div_pos h jp
  obtain ⟨M,mp,d⟩ := progression hm (period m) (code_period _) lo
  exact ⟨M,mp,fun S => S.build jp ((div_lt_iff₀ p).mp hJ) d⟩

end
end RichBasis.Wide
