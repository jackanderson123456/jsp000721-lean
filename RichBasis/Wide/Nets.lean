import RichBasis.Wide.TestsPhase

/-!
# Reserves for all phases away from a test

The two ends of a block give one-sided approximations on either side
of zero. In the range where a negative phase could itself cancel a
wide arm pattern, use a full set of wide arms instead.
-/

namespace RichBasis.Wide

open Finset Filter Powers
noncomputable section
variable {m : ℕ}

namespace Size

variable (S : Size m)

def Away (r z : ℝ) := z < -(4*r/5) ∨ 4*r/5 < z

def Protected (b : Bool) (t : ℝ) : Prop :=
  ∀ j < S.K, Clear m (S.rad b) (t + j*S.step)

private theorem ideal (b : Bool) (z : ℝ) (lo : -pole m ≤ z) (hi : z ≤ pole m)
    (out : Away (S.rad b) z) :
    ∃ a, -turn m ≤ a ∧ a ≤ turn m ∧ ∃ k < S.K, ∀ t : ℝ, a-S.tol ≤ t → t ≤ a+S.tol →
      S.Protected b t ∧ ∀ δ x, Near (turn m) δ z 0 →
        Near (turn m) x (t+k*S.step) S.tol → Good m (S.rad b) (δ-x) := by
  have hm := real_m S.hm
  have hp := peak_large S.hm
  have hr := S.rad_pos b
  have hu := S.rad_le b
  have ht := S.tiny b
  have kn := S.kpos
  unfold pole at lo hi
  rcases out with ne|po
  · by_cases e : z < -10*(m:ℝ)
    · refine ⟨z - peak m,by unfold turn; linarith,by unfold turn; linarith,0,kn,?_⟩
      intro t g k
      constructor
      · intro j hj
        obtain ⟨f,v⟩ := S.offset (j := j) (by omega)
        exact .inr (.inr ⟨by linarith,by linarith⟩)
      · intro δ x d h
        simp only [Nat.cast_zero,zero_mul,add_zero] at h
        exact .inr ((d.sub h).move (by linarith) (by linarith))
    · let l := S.K-1
      have hl : l < S.K := by unfold l; omega
      obtain ⟨low,up⟩ := S.offset (j := l) (by omega)
      refine ⟨z - S.rad b/2 - l*S.step,by unfold turn; linarith,by unfold turn; linarith,l,hl,?_⟩
      intro t g k
      constructor
      · intro j hj
        have u : (j:ℝ) ≤ l := by exact_mod_cast (show j ≤ l by unfold l; omega)
        have v := mul_le_mul_of_nonneg_right u S.spos.le
        have f := mul_nonneg (Nat.cast_nonneg j) S.spos.le
        exact .inr (.inl ⟨by linarith,by linarith⟩)
      · intro δ x d h
        exact .inl ((d.sub h).move (by linarith) (by linarith))
  · refine ⟨z + S.rad b/2,by unfold turn; linarith,by unfold turn; linarith,0,kn,?_⟩
    intro t g k
    constructor
    · intro j hj
      obtain ⟨f,v⟩ := S.offset (j := j) (by omega)
      exact .inl ⟨by linarith,by linarith⟩
    · intro δ x d h
      simp only [Nat.cast_zero,zero_mul,add_zero] at h
      exact .inl ((d.sub h).move (by linarith) (by linarith))

structure Nets where
  n : ℕ
  reserve : Bool → Fin n → ℝ
  safe : ∀ b l, S.Protected b (reserve b l)
  cover : ∀ b z, -pole m ≤ z → z ≤ pole m → Away (S.rad b) z →
    ∃ l, ∃ k < S.K, ∀ δ x, Near (turn m) δ z 0 →
      Near (turn m) x (reserve b l+k*S.step) S.tol → Good m (S.rad b) (δ-x)
  q : ℕ
  shift : Fin q → ℝ
  bounds : ∀ g, 6*peak m ≤ shift g ∧ shift g ≤ 14*peak m
  approx : ∀ z, 7*peak m ≤ z → z ≤ 13*peak m →
    ∃ g, z-1/100 ≤ shift g ∧ shift g ≤ z+1/100

theorem nets_exist : Nonempty S.Nets := by
  classical
  obtain ⟨n,t,nt⟩ := grid_exists (turn m) S.tol S.tpos
  obtain ⟨q,w,qw⟩ := grid_exists (turn m) (1/100) (by norm_num)
  let reserve := fun b j => if S.Protected b (t j) then t j else pole m
  let shift := fun j => if 6*peak m ≤ w j ∧ w j ≤ 14*peak m then w j else pole m
  have hm := real_m S.hm
  have hp := peak_large S.hm
  refine ⟨⟨n,reserve,?_,?_,q,shift,?_,?_⟩⟩
  · intro b j
    unfold reserve
    split
    · assumption
    intro i hi
    exact S.far (by omega) (by unfold pole; linarith) (by unfold pole; linarith)
  · intro b z lo hi out
    obtain ⟨a,g,k,l,hl,p⟩ := S.ideal b z lo hi out
    obtain ⟨j,hj,hj'⟩ := nt a g k
    obtain ⟨e,f⟩ := p _ hj hj'
    refine ⟨j,l,hl,?_⟩
    simpa only [reserve,if_pos e] using f
  · intro g
    unfold shift
    split
    · assumption
    · unfold pole; constructor <;> linarith
  · intro z lo hi
    obtain ⟨j,h,k⟩ := qw z (by unfold turn; linarith) (by unfold turn; linarith)
    have e : 6*peak m ≤ w j ∧ w j ≤ 14*peak m := ⟨by linarith,by linarith⟩
    exact ⟨j,by simpa only [shift,if_pos e] using h,by simpa only [shift,if_pos e] using k⟩

end Size

end
end RichBasis.Wide
