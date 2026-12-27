import RichBasis.Wide.Parameters

/-!
# Which positions can occur at a test?
-/

namespace RichBasis.Wide

open Finset Filter Powers
noncomputable section
variable {m : ℕ}

/-- The angle of an anchor occurring at a test. -/
def Candidate (m : ℕ) (r a : ℝ) : Prop :=
  Near (turn m) a 0 (11*r/10) ∨
  ∃ z, 90*(m:ℝ) ≤ z ∧ z ≤ peak m + m ∧ Near (turn m) a (-z) 0

/-- A phase for which there are many arm representations. -/
def Good (m : ℕ) (r a : ℝ) : Prop :=
  Near (turn m) a 0 (9*r/10) ∨ Near (turn m) a (peak m) (1/2)

namespace Size
variable (S : Size m) {a c : ℝ} {b : Bool}

/-- All these intervals stay away from the possible angles at a test. -/
def Clear (m : ℕ) (r c : ℝ) : Prop :=
  (6*r/5 ≤ c ∧ c ≤ 15*peak m) ∨
  (-50*(m:ℝ) ≤ c ∧ c ≤ -(6*r/5)) ∨
  (-15*peak m ≤ c ∧ c ≤ -peak m - 2*m)

theorem avoids (hc : Clear m (S.rad b) c) (h : Near (turn m) a c S.tol) :
    ¬ Candidate m (S.rad b) a := by
  have hm := real_m S.hm
  have u := peak_large S.hm
  have f := S.tiny b
  have l := S.rad_le b
  have p := S.rad_pos b
  have v := turn_pos S.hm
  rintro (g|⟨z,hz,kz,g⟩)
  · have t := h.symm.trans g
    rcases hc with ⟨e,k⟩|⟨e,k⟩|⟨e,k⟩
    · exact Near.gap v (by linarith) (by unfold turn; linarith) t
    · exact Near.gap v (by linarith) (by unfold turn; linarith) t.symm
    · exact Near.gap v (by linarith) (by unfold turn; linarith) t.symm
  · have t := h.symm.trans g
    rcases hc with ⟨e,k⟩|⟨e,k⟩|⟨e,k⟩
    · exact Near.gap v (by linarith) (by unfold turn; linarith) t
    · exact Near.gap v (by linarith) (by unfold turn; linarith) t
    · exact Near.gap v (by linarith) (by unfold turn; linarith) t.symm

theorem far {j : ℕ} (hj : j ≤ 2*S.K) (lo : 6*peak m ≤ c) (hi : c ≤ 14*peak m) :
    Clear m (S.rad b) (c+j*S.step) := by
  have hm := real_m S.hm
  have u := peak_large S.hm
  have r := S.rad_le b
  obtain ⟨e,f⟩ := S.offset hj
  left
  constructor <;> linarith

theorem fine_test {j k : ℕ} (hj : j ≤ 2*S.K) (hk : k ≤ 2*S.K)
    (h : Near (turn m) a (-(k*S.step)+j*S.step) S.tol)
    (c : Candidate m (S.rad false) a) : j = k := by
  obtain ⟨t,u⟩ := S.offset hj
  obtain ⟨v,w⟩ := S.offset hk
  have f := real_m S.hm
  have p := peak_large S.hm
  have r : S.rad false = S.step/10 := rfl
  rcases lt_trichotomy j k with h'|h'|h'
  · have e : (j:ℝ)+1 ≤ k := by exact_mod_cast h'
    have b := mul_le_mul_of_nonneg_right e S.spos.le
    exact (S.avoids (.inr (.inl ⟨by linarith,by linarith [S.spos]⟩)) h c).elim
  · exact h'
  · have e : (k:ℝ)+1 ≤ j := by exact_mod_cast h'
    have b := mul_le_mul_of_nonneg_right e S.spos.le
    exact (S.avoids (.inl ⟨by linarith [S.spos],by linarith⟩) h c).elim

def windowCount (m : ℕ) := 2*(m+1)+1
def mid (l : Fin (windowCount m)) := (l.val*500+200)*S.W

theorem mid_inside (l : Fin (windowCount m)) :
    S.mid l + 100*S.W < S.K := by
  have ht : l.val < 2*(m+1)+1 := l.isLt
  have up : l.val*500+200+100 < 100*rank m := by unfold rank; omega
  unfold mid K lengthK
  rw [← Nat.add_mul,mul_right_comm 100 S.W (rank m)]
  exact Nat.mul_lt_mul_of_pos_right up S.hw

theorem broad_test {j : ℕ} (hj : j < S.K) (l : Fin (windowCount m))
    (h : Near (turn m) a (-(S.mid l*S.step)+j*S.step) S.tol)
    (c : Candidate m (S.rad true) a) :
    -(2*wide m) ≤ -(S.mid l*S.step)+j*S.step ∧
      -(S.mid l*S.step)+j*S.step ≤ 2*wide m := by
  have hm := S.mid_inside l
  obtain ⟨t,u⟩ := S.offset (j := j) (by omega)
  obtain ⟨v,w⟩ := S.offset (j := S.mid l) (by omega)
  have p := real_m S.hm
  have q := peak_large S.hm
  have r : S.rad true = wide m := rfl
  have nn := wide_pos m
  constructor
  · by_contra! e
    exact (S.avoids (.inr (.inl ⟨by linarith,by linarith⟩)) h c).elim
  · by_contra! e
    exact (S.avoids (.inl ⟨by linarith,by linarith⟩) h c).elim

theorem broad_disjoint {j : ℕ} {l k : Fin (windowCount m)}
    (lt : l < k) (a : -(2*wide m) ≤ -(S.mid k*S.step)+j*S.step)
    (b : -(S.mid l*S.step)+j*S.step ≤ 2*wide m) : False := by
  have up : S.mid l + 500*S.W ≤ S.mid k := by
    unfold mid
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by have := Fin.lt_def.mp lt; omega)
  have r : (S.mid l:ℝ) + 500*S.W ≤ S.mid k := by exact_mod_cast up
  have lo := mul_le_mul_of_nonneg_right r S.spos.le
  linarith [S.ws,wide_pos m]

theorem central {δ z : ℝ} (hδ : Near (turn m) δ z 0)
    (lo : -(4*S.rad b/5) ≤ z) (hi : z ≤ 4*S.rad b/5)
    (hc : -(S.rad b/20) ≤ c) (kc : c ≤ S.rad b/20)
    (h : Near (turn m) a c S.tol) : Good m (S.rad b) (δ-a) := by
  have := S.tiny b
  have := S.rad_pos b
  left
  exact (hδ.sub h).move (by linarith) (by linarith)

theorem broad_close (l : Fin (windowCount m)) (j : Fin S.W) :
    S.mid l + j.val < S.K ∧
    -(S.rad true/20) ≤ -(S.mid l*S.step)+(S.mid l+j.val:ℕ)*S.step ∧
    -(S.mid l*S.step)+(S.mid l+j.val:ℕ)*S.step ≤ S.rad true/20 := by
  have k := S.mid_inside l
  have t : (j.val:ℝ) ≤ S.W := by exact_mod_cast j.isLt.le
  have lo := mul_nonneg (Nat.cast_nonneg j.val) S.spos.le
  have hi := mul_le_mul_of_nonneg_right t S.spos.le
  have r : S.rad true = wide m := rfl
  refine ⟨by omega,?_⟩
  push_cast
  constructor <;> linarith [S.ws,wide_pos m]

end Size

end
end RichBasis.Wide
