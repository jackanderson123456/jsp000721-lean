import RichBasis.Wide.Basics

/-!
# Scales, bands and counting intervals

At a stage the basic interval length is V. Use U = 1000 h V,
G = 1000 h U, D = 1000 h G and N = h D. Growth between stages
has a lower bound only.
-/

namespace RichBasis.Wide

open Finset Filter Powers
noncomputable section
variable {m : ℕ}

def factor (m : ℕ) := 1000*(m+1)
def ratioN (m : ℕ) := (m+1)*factor m*factor m
def cost (m : ℕ) := ratioN m*factor m
def rate (m : ℕ) := 100*(m+1)*cost m
def spacing (m : ℕ) := 4*rate m

theorem factor_pos (m : ℕ) : 0 < factor m := by unfold factor; omega

theorem ratio_pos (m : ℕ) : 0 < ratioN m := by
  have := factor_pos m; unfold ratioN; positivity

theorem cost_pos (m : ℕ) : 0 < cost m := by
  have := factor_pos m; have := ratio_pos m; unfold cost; positivity

theorem rate_lower (m : ℕ) : 100*(m+1)*(m+1) ≤ rate m := by
  have a := factor_pos m
  have b : m+1 ≤ (m+1)*factor m := Nat.le_mul_of_pos_right _ a
  have c := b.trans (Nat.le_mul_of_pos_right _ a)
  have e := c.trans (Nat.le_mul_of_pos_right _ a)
  exact Nat.mul_le_mul_left _ e

theorem rate_pos (m : ℕ) : 0 < rate m := by
  exact (show 0 < 100*(m+1)*(m+1) by positivity).trans_le (rate_lower m)

theorem spacing_two (m : ℕ) : 2 ≤ spacing m := by unfold spacing; have := rate_pos m; omega

theorem tiny_eq (m x : ℕ) : factor m * x = 1000*(m*x + x) := by
  rw [factor,Nat.mul_assoc,Nat.succ_mul m]

structure Scales (m : ℕ) where
  hm : 2 ≤ m
  V : ℕ → ℕ
  large : ∀ i, period m < V i
  sep : ∀ {i j}, i < j → spacing m * V i < V j

namespace Scales
variable (s : Scales m)
variable {i j n : ℕ}

def U (i : ℕ) := factor m*s.V i
def G (i : ℕ) := factor m*s.U i
def D (i : ℕ) := factor m*s.G i
def N (i : ℕ) := (m+1)*s.D i

theorem vpos (i : ℕ) : 0 < s.V i := (period_pos m).trans (s.large i)

theorem ueq (i : ℕ) : s.U i = 1000*(m*s.V i+s.V i) := tiny_eq _ _
theorem geq (i : ℕ) : s.G i = 1000*(m*s.U i+s.U i) := tiny_eq _ _
theorem deq (i : ℕ) : s.D i = 1000*(m*s.G i+s.G i) := tiny_eq _ _
theorem neq (i : ℕ) : s.N i = m*s.D i+s.D i := Nat.succ_mul _ _

theorem vu (i : ℕ) : 1000*s.V i ≤ s.U i := by rw [s.ueq]; omega
theorem ug (i : ℕ) : 1000*s.U i ≤ s.G i := by rw [s.geq]; omega
theorem gd (i : ℕ) : 1000*s.G i ≤ s.D i := by rw [s.deq]; omega
theorem dn (i : ℕ) : s.D i ≤ s.N i := by rw [s.neq]; omega

theorem ud (i : ℕ) : 1000000*s.U i ≤ s.D i := by
  have := s.ug i; have := s.gd i; omega

theorem un (i : ℕ) : 1000000*s.U i ≤ s.N i := (s.ud i).trans (s.dn i)
theorem upos (i : ℕ) : 0 < s.U i := by have := s.vpos i; have := s.vu i; omega

theorem ratio (i : ℕ) : s.N i = ratioN m * s.U i := by
  rw [N,D,G,ratioN]; simp only [mul_assoc]

theorem price (i : ℕ) : s.N i = cost m * s.V i := by
  rw [s.ratio,U,cost,mul_assoc]

theorem far (h : i < j) : 400*(m+1)*s.N i < s.V j := by
  rw [show 400*(m+1)*s.N i = spacing m * s.V i by rw [s.price,spacing,rate]; ring]
  exact s.sep h

theorem earlier (h : i < j) : 400*s.N i < s.V j :=
  (Nat.mul_le_mul_right _ (show 400 ≤ 400*(m+1) by omega)).trans_lt (s.far h)

theorem vmono : StrictMono s.V := by
  intro i j h
  have p : 0 < spacing m := by have := spacing_two m; omega
  exact (Nat.le_mul_of_pos_left _ p).trans_lt (s.sep h)

theorem umono : StrictMono s.U := by
  intro i j h
  exact Nat.mul_lt_mul_of_pos_left (s.vmono h) (factor_pos m)

def Window (s : Scales m) (i n : ℕ) := s.U i ≤ n ∧ n < s.U (i+1)

theorem windows (l : ℕ) : ∀ᶠ n in atTop, ∃ i ≥ l, s.Window i n := by
  apply (eventually_ge_atTop (s.U l)).mono
  intro n hn
  have h : ∃ k, n < s.U k := ⟨n+1,s.umono.id_le _⟩
  have hu := Nat.find_spec h
  have hl : l < Nat.find h := by
    by_contra! e
    have := s.umono.monotone e
    omega
  match e : Nat.find h with
  | 0 => omega
  | i+1 =>
    have low := Nat.find_min h (show i < Nat.find h by omega)
    rw [e] at hu
    exact ⟨i,by omega,le_of_not_gt low,hu⟩

theorem local_width (h : n ≤ 100*(m+1)*s.N i) : n / rate m ≤ s.V i := by
  have a : n ≤ s.V i * rate m := by
    rw [mul_comm (s.V i),rate,mul_assoc _ (cost m),← s.price]; exact h
  exact Nat.div_le_of_le_mul (by rwa [mul_comm])

end Scales

end
end RichBasis.Wide
