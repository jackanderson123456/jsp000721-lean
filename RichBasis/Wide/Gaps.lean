import RichBasis.Wide.Parameters

/-!
# Uniformly bounded gaps in each residue class

Two progressions work at the same angle. The coarser accuracy uses
step Q, the finer accuracy step QJ. Only the latter gap bound may
depend on W.
-/

namespace RichBasis.Wide

open Finset Filter Powers
noncomputable section
variable {m : ℕ}

/-- The unreduced phase. -/
def wave (θ : ℝ) (x : ℕ) := θ * x

theorem wave_add (θ : ℝ) (x y : ℕ) : wave θ (x+y) = wave θ x + wave θ y := by
  simp [wave,mul_add]

theorem wave_sub (θ : ℝ) {x y : ℕ} (le : y ≤ x) :
    wave θ (x-y) = wave θ x - wave θ y := by
  simp [wave,Nat.cast_sub le,mul_sub]

theorem wave_sum {ι : Type} (θ : ℝ) (I : Finset ι) (f : ι → ℕ) :
    wave θ (∑ i ∈ I, f i) = ∑ i ∈ I, wave θ (f i) := by
  simp [wave,Nat.cast_sum,mul_sum]

theorem wave_mul (θ : ℝ) (x y : ℕ) : wave θ (x*y) = y * wave θ x := by
  unfold wave
  push_cast
  ring

theorem tag_shift {d : ℕ} (h : code m d = 0) (x j : ℕ) :
    tag m (x+d*j) = tag m x := by
  have e : code m (d*j) = 0 := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ,code_add,h,ih,zero_add]
  rw [tag,stamp,code_add,e,add_zero]
  rfl

def Dense (m M : ℕ) (θ r : ℝ) : Prop :=
  ∀ (z : Label m) (n : ℕ) (t : ℝ), ∃ x : ℕ, n < x ∧ x ≤ n+M ∧
    tag m x = z ∧ Near (turn m) (wave θ x) t r

variable {M J : ℕ} {θ r a : ℝ}

theorem Dense.mono (e : Dense m M θ r) (h : r ≤ a) : Dense m M θ a := by
  intro z n t
  obtain ⟨x,hx,u,g,p⟩ := e z n t
  exact ⟨x,hx,u,g,p.mono h⟩

theorem Dense.many {q T : ℕ} (h : Dense m M θ r) (big : M*q ≤ T)
    (z : Label m) (n : ℕ) (t : ℝ) :
    ∃ f : Fin q → ℕ, Function.Injective f ∧ ∀ i, n < f i ∧ f i ≤ n+T ∧
      tag m (f i) = z ∧ Near (turn m) (wave θ (f i)) t r := by
  choose f lo hi tag' ok using fun i : Fin q => h z (n+M*i.val) t
  have inc : StrictMono f := by
    intro i j hij
    have a := Nat.mul_le_mul_left M (show i.val+1 ≤ j.val from hij)
    rw [Nat.mul_succ] at a
    have := hi i
    have := lo j
    omega
  refine ⟨f,inc.injective,fun i => ⟨?_,?_,tag' i,ok i⟩⟩
  · have := lo i; omega
  · have a := Nat.mul_le_mul_left M i.isLt
    rw [Nat.mul_succ] at a
    have := hi i
    omega

theorem progression (hm : 2 ≤ m) (d : ℕ) (hd : code m d = 0) {ρ : ℝ} (hp : 0 < ρ) :
    ∃ M : ℕ, 0 < M ∧ ∀ (θ s r : ℝ), ρ ≤ s → s ≤ r →
      Near (turn m) (wave θ d) s 0 → Dense m M θ r := by
  obtain ⟨k,hk⟩ := exists_nat_gt (turn m / ρ)
  refine ⟨period m+d*k,by have := period_pos m; omega,?_⟩
  intro θ s r lo hi near z n t
  let x := point z n 0
  obtain ⟨hx,hx'⟩ := point_first z n
  have ps := hp.trans_le lo
  obtain ⟨a,l,u,g⟩ := Near.lift_between (turn_pos hm) (t-wave θ x) 0
  rw [zero_add] at u
  let j := ⌊a/s⌋₊
  have h : (j:ℝ)*s ≤ a :=
    (le_div_iff₀ ps).mp (Nat.floor_le (div_nonneg l ps.le))
  have v : a < (j+1:ℝ)*s := (div_lt_iff₀ ps).mp (Nat.lt_floor_add_one _)
  have jk : j ≤ k := by
    have b := mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg j)
    have f : (j:ℝ) ≤ turn m / ρ := (le_div_iff₀ hp).mpr (by linarith)
    exact_mod_cast f.trans hk.le
  refine ⟨x+d*j,by unfold x; omega,?_,(tag_shift hd x j).trans (point_tag _ _ _),?_⟩
  · have := Nat.mul_le_mul_left d jk
    unfold x; omega
  rw [wave_add,wave_mul]
  have e := (near.mul j).move (b := a) (s := r) (by linarith) (by linarith)
  have f := (Near.same (turn m) (wave θ x)).add (e.trans g.symm)
  simpa only [add_sub_cancel,zero_add,add_zero] using f

structure Rotation (m M : ℕ) (S : Size m) where
  d : ℕ
  dp : 0 < d
  period_d : code m d = 0
  fineGap : ℕ
  finePos : 0 < fineGap
  bot : ℝ
  top : ℝ
  room : bot < top
  tracks : ∀ θ, bot ≤ θ → θ ≤ top → Near (turn m) (wave θ d) S.step S.drift
  coarse : ∀ θ, bot ≤ θ → θ ≤ top → Dense m M θ (slit m (wide m))
  fine : ∀ θ, bot ≤ θ → θ ≤ top → Dense m fineGap θ (slit m (S.step/10))

theorem slit_small (m : ℕ) (r : ℝ) (hr : 0 < r) (hu : r ≤ 1) :
    slit m r ≤ 1 := by linarith [slit_le hr.le m]

end
end RichBasis.Wide
