import RichBasis.Wide.Basics

/-!
# Elementary estimates on a circle of circumference L
-/

namespace RichBasis.Wide

open Finset Filter Powers
noncomputable section
variable {m : ℕ}

/-- Circular distance at most r. -/
def Near (L x a r : ℝ) : Prop :=
  ∃ k : ℤ, a - r + k*L ≤ x ∧ x ≤ a + r + k*L

namespace Near

variable {L x y a b r s : ℝ}

theorem of_bounds (h : a-r ≤ x) (k : x ≤ a+r) : Near L x a r :=
  ⟨0,by simpa only [Int.cast_zero,zero_mul,add_zero] using h,
     by simpa only [Int.cast_zero,zero_mul,add_zero] using k⟩

theorem same (L x : ℝ) : Near L x x 0 := of_bounds (by simp) (by simp)

theorem zero (L : ℝ) : Near L 0 0 0 := same _ _

theorem symm (h : Near L x a r) : Near L a x r := by
  obtain ⟨k,u,v⟩ := h
  refine ⟨-k,?_,?_⟩ <;> push_cast <;> linarith

theorem mono (h : Near L x a r) (e : r ≤ s) : Near L x a s := by
  obtain ⟨k,u,v⟩ := h
  exact ⟨k,by linarith,by linarith⟩

theorem move (h : Near L x a r) (e : a+r ≤ b+s) (f : b-s ≤ a-r) : Near L x b s := by
  obtain ⟨k,u,v⟩ := h
  exact ⟨k,by linarith,by linarith⟩

theorem lift (h : Near L x a r) : ∃ t, a-r ≤ t ∧ t ≤ a+r ∧ Near L x t 0 := by
  obtain ⟨k,u,v⟩ := h
  exact ⟨x-k*L,by linarith,by linarith,k,by linarith,by linarith⟩

theorem add (h : Near L x a r) (g : Near L y b s) : Near L (x+y) (a+b) (r+s) := by
  obtain ⟨k,u,v⟩ := h
  obtain ⟨l,p,q⟩ := g
  refine ⟨k+l,?_,?_⟩ <;> push_cast <;> linarith

theorem sub (h : Near L x a r) (g : Near L y b s) : Near L (x-y) (a-b) (r+s) := by
  obtain ⟨k,u,v⟩ := h
  obtain ⟨l,p,q⟩ := g
  refine ⟨k-l,?_,?_⟩ <;> push_cast <;> linarith

theorem trans (h : Near L x a r) (g : Near L a b s) : Near L x b (r+s) := by
  obtain ⟨k,u,v⟩ := h
  obtain ⟨l,p,q⟩ := g
  refine ⟨k+l,?_,?_⟩ <;> push_cast <;> linarith

theorem mul (h : Near L x a r) (j : ℕ) : Near L (j*x) (j*a) (j*r) := by
  obtain ⟨k,u,v⟩ := h
  have hj : (0:ℝ) ≤ j := Nat.cast_nonneg _
  refine ⟨j*k,?_,?_⟩ <;> push_cast <;>
    linarith only [mul_le_mul_of_nonneg_left u hj,mul_le_mul_of_nonneg_left v hj]

theorem sum {ι : Type} (I : Finset ι) {f g r : ι → ℝ}
    (h : ∀ i ∈ I, Near L (f i) (g i) (r i)) :
    Near L (∑ i ∈ I, f i) (∑ i ∈ I, g i) (∑ i ∈ I, r i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using zero L
  | @insert a I ha ih =>
    rw [sum_insert ha,sum_insert ha,sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))

theorem sum_const {ι : Type} (I : Finset ι) {f : ι → ℝ} (a r : ℝ)
    (h : ∀ i ∈ I, Near L (f i) a r) :
    Near L (∑ i ∈ I, f i) (#I*a) (#I*r) := by
  simpa using sum I (g := fun _ => a) (r := fun _ => r) h

theorem gap (hl : 0 < L) (low : a+r < x) (high : x < a-r+L) : ¬ Near L x a r := by
  rintro ⟨k,u,v⟩
  rcases le_or_gt k 0 with h|h
  · have h' : (k:ℝ) ≤ 0 := by exact_mod_cast h
    linarith [mul_nonpos_of_nonpos_of_nonneg h' hl.le]
  · have h' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    linarith [mul_le_mul_of_nonneg_right h' hl.le]

theorem lift_between (hl : 0 < L) (x a : ℝ) :
    ∃ t, a ≤ t ∧ t < a+L ∧ Near L x t 0 := by
  let k := ⌊(x-a)/L⌋
  have u : k*L ≤ x-a := (le_div_iff₀ hl).mp (Int.floor_le _)
  have v : x-a < (k+1:ℝ)*L := (div_lt_iff₀ hl).mp (Int.lt_floor_add_one _)
  exact ⟨x-k*L,by linarith,by linarith,k,by linarith,by linarith⟩

theorem center (hl : 0 < L) (x : ℝ) :
    ∃ t, -L/2 ≤ t ∧ t ≤ L/2 ∧ Near L x t 0 := by
  obtain ⟨t,lo,hi,h⟩ := lift_between hl x (-L/2)
  exact ⟨t,lo,by linarith,h⟩

theorem of_add_period (h : Near L x (a+L) r) : Near L x a r := by
  obtain ⟨k,u,v⟩ := h
  refine ⟨k+1,?_,?_⟩ <;> push_cast <;> linarith

end Near

/-- A finite net. Its size may depend on both the length and the tolerance. -/
theorem grid_exists (A r : ℝ) (hr : 0 < r) :
    ∃ k : ℕ, ∃ t : Fin k → ℝ, ∀ x, -A ≤ x → x ≤ A →
      ∃ j, x-r ≤ t j ∧ t j ≤ x+r := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((A+A)/r)
  refine ⟨n,fun i => i.val*r - A,fun x lo hi => ?_⟩
  let j := ⌊(x+A)/r⌋₊
  have hu : (j:ℝ) ≤ (x+A)/r := Nat.floor_le (div_nonneg (by linarith) hr.le)
  have hj : j < n := by
    have hx := div_le_div_of_nonneg_right (show x+A ≤ A+A by linarith) hr.le
    exact_mod_cast (lt_of_le_of_lt (hu.trans hx) hn)
  have h1 := (le_div_iff₀ hr).mp hu
  have h2 : x+A < ((j:ℝ)+1)*r := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one _)
  exact ⟨⟨j,hj⟩,by dsimp; linarith,by dsimp; linarith⟩

end
end RichBasis.Wide
