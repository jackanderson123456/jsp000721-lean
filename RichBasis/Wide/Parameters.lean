import RichBasis.Wide.Circle

/-!
# Parameters for the two tests

The nonnegative integer W is chosen after the estimates for the wider
phase intervals. In contrast, the number of independent blocks for the
fine tests can be chosen after W. The modulus of the labels is already fixed.
-/

namespace RichBasis.Wide

open Finset Filter Powers
noncomputable section
variable {m : ℕ}

def hub (m : ℕ) : ℝ := 100*m
def peak (m : ℕ) : ℝ := m * hub m
def turn (m : ℕ) : ℝ := 20 * peak m
def pole (m : ℕ) : ℝ := 10 * peak m
def rank (m : ℕ) := 100*(m+1)
def wide (m : ℕ) : ℝ := 1 / rank m
def slit (m : ℕ) (r : ℝ) : ℝ := r / (100*(m+1:ℝ))
def lengthK (m w : ℕ) := 100*w*rank m

theorem rank_pos (m : ℕ) : 0 < rank m := by unfold rank; omega

theorem wide_pos (m : ℕ) : 0 < wide m := by
  have := rank_pos m
  unfold wide
  positivity

theorem wide_le (m : ℕ) : wide m ≤ 1/100 := by
  have h : (100:ℝ) ≤ rank m := by exact_mod_cast (show 100 ≤ rank m by unfold rank; omega)
  exact one_div_le_one_div_of_le (by norm_num) h

theorem slit_pos {r : ℝ} (hr : 0 < r) (m : ℕ) : 0 < slit m r := by
  unfold slit; positivity

theorem slit_le {r : ℝ} (hr : 0 ≤ r) (m : ℕ) : slit m r ≤ r/100 := by
  exact div_le_div_of_nonneg_left hr (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) m; linarith)

theorem slit_mul {r : ℝ} (hr : 0 ≤ r) (m : ℕ) : (m:ℝ)*slit m r ≤ r/100 := by
  have b : 0 < 100*((m:ℝ)+1) := by positivity
  have e := div_mul_cancel₀ r b.ne'
  change slit m r * (100*((m:ℝ)+1)) = r at e
  have h : 0 ≤ slit m r := div_nonneg hr b.le
  linarith

theorem real_m (hm : 2 ≤ m) : (2:ℝ) ≤ m := by exact_mod_cast hm

theorem hub_large (hm : 2 ≤ m) : 200 ≤ hub m := by
  unfold hub; linarith [real_m hm]

theorem peak_large (hm : 2 ≤ m) : 200*(m:ℝ) ≤ peak m := by
  exact mul_comm (200:ℝ) (m:ℝ) ▸ mul_le_mul_of_nonneg_left (hub_large hm) (Nat.cast_nonneg m)

theorem turn_pos (hm : 2 ≤ m) : 0 < turn m := by
  unfold turn; linarith [real_m hm,peak_large hm]

structure Size (m : ℕ) where
  hm : 2 ≤ m
  W : ℕ
  hw : 1 ≤ W

namespace Size
variable (S : Size m)

def K := lengthK m S.W
def step : ℝ := 1 / S.K
def tol : ℝ := S.step / 1000
def drift : ℝ := S.tol / (4*S.K)
def rad (b : Bool) : ℝ := if b then wide m else S.step/10
def pinLen := 2*S.K+1

theorem kw : 100*S.W ≤ S.K := by
  have h := Nat.mul_le_mul_left (100*S.W) (show 1 ≤ rank m from rank_pos m)
  simpa [K,lengthK] using h

theorem kpos : 0 < S.K := by have := S.kw; have := S.hw; omega

theorem spos : 0 < S.step := by have := S.kpos; unfold step; positivity

theorem tpos : 0 < S.tol := by have := S.spos; unfold tol; positivity

theorem dpos : 0 < S.drift := by
  have := S.tpos; have := S.kpos; unfold drift; positivity

@[simp] theorem ks : (S.K:ℝ)*S.step = 1 := by
  have h := S.kpos
  rw [step,mul_one_div_cancel (by positivity)]

theorem ws : (100:ℝ)*S.W*S.step = wide m := by
  have p := rank_pos m
  have q := S.hw
  rw [step,K,lengthK,wide]
  push_cast
  have h : (0:ℝ) < S.W := by exact_mod_cast q
  field_simp

theorem s_small : S.step ≤ wide m / 100 := by
  have h : (1:ℝ) ≤ S.W := by exact_mod_cast S.hw
  have k := mul_le_mul_of_nonneg_right h S.spos.le
  linarith [S.ws]

theorem rad_pos (b : Bool) : 0 < S.rad b := by
  unfold rad
  split
  · exact wide_pos _
  · have := S.spos; positivity

theorem rad_bounds (b : Bool) : S.step / 10 ≤ S.rad b ∧ S.rad b ≤ wide m := by
  have := S.s_small
  have := S.spos
  unfold rad
  split <;> constructor <;> linarith

theorem rad_le (b : Bool) : S.rad b ≤ 1/100 := (S.rad_bounds b).2.trans (wide_le _)

theorem tiny (b : Bool) : S.tol ≤ S.rad b / 100 := by
  unfold tol
  linarith [(S.rad_bounds b).1]

theorem tol_le : S.tol ≤ 1/10000 := by linarith [S.tiny false,S.rad_le false]

theorem offset {j : ℕ} (hj : j ≤ 2*S.K) : 0 ≤ (j:ℝ)*S.step ∧ (j:ℝ)*S.step ≤ 2 := by
  constructor
  · exact mul_nonneg (Nat.cast_nonneg _) S.spos.le
  have h : (j:ℝ) ≤ 2*S.K := by exact_mod_cast hj
  linarith [mul_le_mul_of_nonneg_right h S.spos.le,S.ks]

theorem drift_ok {j : ℕ} (hj : j ≤ 2*S.K) : (j:ℝ)*S.drift ≤ S.tol/2 := by
  have h : (j:ℝ) ≤ 2*S.K := by exact_mod_cast hj
  have p := S.kpos
  have e : S.drift * (4*S.K) = S.tol := div_mul_cancel₀ _ (by positivity)
  linarith [mul_le_mul_of_nonneg_right h S.dpos.le]

theorem tracks {d x j : ℕ} {θ a : ℝ} (h : Near (turn m) (θ*x) a (S.tol/2))
    (s : Near (turn m) (θ*d) S.step S.drift) (hj : j ≤ 2*S.K) :
    Near (turn m) (θ*↑(x+d*j)) (a+j*S.step) S.tol := by
  have g := (h.add (s.mul j)).mono (show S.tol/2+j*S.drift ≤ S.tol by linarith [S.drift_ok hj])
  rw [show θ*↑(x+d*j) = θ*x+(j:ℝ)*(θ*d) by push_cast; ring]
  exact g

end Size

end
end RichBasis.Wide
