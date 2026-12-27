import RichBasis.Rising.Catalog

/-!
# Separating the thirty-nine noncentral half-steps
-/

namespace RichBasis.Rising

open Finset Filter Powers
open Wide hiding World Layout Plan Block
open Wide.Size
open scoped Classical
noncomputable section
variable {m : ℕ}

namespace Design
variable (P : Design m)

def tone (m : ℕ) (a : ℤ) : ℝ := (a:ℝ)*peak m/2

theorem tone0 (m : ℕ) : tone m 0 = 0 := by simp [tone]
theorem tone_add (m : ℕ) (a b : ℤ) : tone m (a+b) = tone m a + tone m b := by
  unfold tone
  push_cast
  ring
theorem tone_sub (m : ℕ) (a b : ℤ) : tone m (a-b) = tone m a - tone m b := by
  unfold tone
  push_cast
  ring

def danger (m : ℕ) (x : ℝ) : Prop :=
  ∃ k : ℤ, -peak m - m - 1 + k*turn m ≤ x ∧ x ≤ 1+k*turn m

theorem danger_of_candidate {x a : ℝ}
    (h : Candidate m (P.rad false) x) (e : Near (turn m) x a 1) :
    ∃ k : ℤ, -peak m - m - 2 + k*turn m ≤ a ∧ a ≤ 2+k*turn m := by
  have r := P.rad_le false
  have M := real_m P.hm
  have b := peak_large P.hm
  rcases h with h|⟨z,u,v,h⟩
  · obtain ⟨k,l,t⟩ := e.symm.trans h
    exact ⟨k,by linarith,by linarith⟩
  · obtain ⟨k,l,t⟩ := e.symm.trans h
    exact ⟨k,by linarith,by linarith⟩

theorem code_bound (hm : 2 ≤ m) {a k : ℤ}
    (l : -peak m - m - 2 + k*turn m ≤ tone m a)
    (u : tone m a ≤ peak m + m + 2 + k*turn m) :
    -2 ≤ a-40*k ∧ a-40*k ≤ 2 := by
  have M := real_m hm
  have b := peak_large hm
  have hp : 0 ≤ peak m := by linarith
  unfold turn tone at l u
  constructor
  · by_contra! bad
    have q : (a:ℝ) ≤ 40*k - 3 := by exact_mod_cast (show a ≤ 40*k - 3 by omega)
    linarith only [l,b,M,mul_le_mul_of_nonneg_right q hp]
  · by_contra! bad
    have q : 40*(k:ℝ) + 3 ≤ a := by exact_mod_cast (show 40*k + 3 ≤ a by omega)
    linarith only [u,b,M,mul_le_mul_of_nonneg_right q hp]

theorem code_hit {x : ℝ} {a : ℤ}
    (h : Candidate m (P.rad false) x)
    (e : Near (turn m) x (tone m a) 1) :
    ∃ k : ℤ, -2 ≤ a-40*k ∧ a-40*k ≤ 0 := by
  obtain ⟨k,l,u⟩ := P.danger_of_candidate h e
  have M := real_m P.hm
  have b := peak_large P.hm
  have hp : 0 ≤ peak m := by linarith
  refine ⟨k,(code_bound P.hm l (by linarith)).1,?_⟩
  by_contra! bad
  have q : 40*(k:ℝ)+1 ≤ a := by exact_mod_cast (show 40*k+1 ≤ a by omega)
  unfold tone turn at u
  linarith only [u,b,M,mul_le_mul_of_nonneg_right q hp]

def TipTone (a : ℤ) := a = 0 ∨ a = 19 ∨ a = 22
def SideTone (a : ℤ) := a = 0 ∨ a = 6 ∨ a = 13 ∨ a = 28
def normal (b : Bool) : ℤ := if b then 13 else 0

theorem normal_side (b : Bool) : SideTone (normal b) := by
  cases b <;> simp [SideTone,normal]

theorem special_only {a c d : ℤ} {x : ℝ} (t : TipTone a) (v : SideTone c)
    (w : SideTone d) (sep : a = 0 → (c = 0 ∧ d = 13) ∨ (c = 13 ∧ d = 0))
    (h : Candidate m (P.rad false) x) (e : Near (turn m) x (tone m (a+c-d)) 1) :
    a = 22 ∧ c = 6 ∧ d = 28 := by
  obtain ⟨k,l,r⟩ := P.code_hit h e
  unfold TipTone at t
  unfold SideTone at v w
  omega

def SafeType (m : ℕ) (x : ℝ) (b : Bool) :=
  ∀ a : ℤ, TipTone a → ¬danger m (tone m a + x - tone m (normal (!b)))

theorem safe_exists (hm : 2 ≤ m) (x : ℝ) : ∃ b : Bool, SafeType m x b := by
  by_contra! fail
  unfold SafeType at fail
  push Not at fail
  obtain ⟨a,t,ka,la,ua⟩ := fail false
  obtain ⟨b,v,kb,lb,ub⟩ := fail true
  have ea : normal (!false) = 13 := rfl
  have eb : normal (!true) = 0 := rfl
  rw [ea] at la ua
  rw [eb,tone0] at lb ub
  have z : tone m (a-b-13) = tone m a - tone m b - tone m 13 := by rw [tone_sub,tone_sub]
  have l : -peak m - m - 2 + ((ka-kb:ℤ):ℝ)*turn m ≤ tone m (a-b-13) := by
    rw [z,Int.cast_sub,sub_mul]
    linarith
  have u : tone m (a-b-13) ≤ peak m + m + 2 + ((ka-kb:ℤ):ℝ)*turn m := by
    rw [z,Int.cast_sub,sub_mul]
    linarith
  have := code_bound hm l u
  unfold TipTone at t v
  omega

def goodType (x : ℝ) := Classical.choose (safe_exists P.hm x)

theorem goodType_safe (x : ℝ) : SafeType m x (P.goodType x) :=
  Classical.choose_spec (safe_exists P.hm x)

theorem stock_safe {a : ℤ} {x y : ℝ} (ha : TipTone a)
    (h : Near (turn m) y (tone m a + x - tone m (normal (!P.goodType x))) P.tol) :
    ¬ Candidate m (P.rad false) y := by
  intro z
  apply P.goodType_safe x a ha
  have l := P.rad_le false
  have M := real_m P.hm
  have b := peak_large P.hm
  have ht := P.tol_le
  rcases z with z|⟨t,u,v,z⟩
  · obtain ⟨k,l',u'⟩ := h.symm.trans z
    exact ⟨k,by linarith,by linarith⟩
  · obtain ⟨k,l',u'⟩ := h.symm.trans z
    exact ⟨k,by linarith,by linarith⟩

theorem far_clear {a x : ℝ} (l : 6*peak m ≤ a) (u : a ≤ 14*peak m)
    (e : Near (turn m) x a 1) : ¬ Candidate m (P.rad false) x := by
  intro h
  obtain ⟨k,b,c⟩ := P.danger_of_candidate h e
  have M := real_m P.hm
  have amount := peak_large P.hm
  have p := turn_pos P.hm
  rcases le_or_gt k 0 with t|t
  · have z : (k:ℝ) ≤ 0 := by exact_mod_cast t
    linarith [mul_nonpos_of_nonpos_of_nonneg z p.le]
  · have z : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    unfold turn at *
    linarith [mul_le_mul_of_nonneg_right z p.le]

theorem diff_clear {x : ℝ} (e : Near (turn m) x (-P.step) P.tol) :
    ¬ Candidate m (P.rad false) x := by
  have b := P.spos
  have r : P.rad false = P.step/10 := rfl
  have M := real_m P.hm
  have l := P.rad_le false
  exact P.toSize.avoids (.inr (.inl ⟨by linarith,by linarith⟩)) e

end Design

end
end RichBasis.Rising
