import RichBasis.Wide.Zones

/-!
# Two simultaneous obstructions force a full packet

The first family reads the number of current positions at spacing D.
The second family perturbs their positions by multiples of G. It can
match the first sum only when all h entries are from this stage.
-/

namespace RichBasis.Wide

open Finset Filter Powers
noncomputable section
variable {m : ℕ}

open Size
open scoped Classical

namespace World
variable (w : World m)

variable {i y c p e q : ℕ} {u : Key m}

private theorem equal_coeff {t x a b : ℕ} (h : x < t)
    (l : a*t ≤ b*t+x) (r : b*t ≤ a*t+x) : a = b := by
  rcases lt_trichotomy a b with t'|eq|t'
  · have h' := Nat.mul_le_mul_right t (show a+1 ≤ b from t')
    rw [Nat.succ_mul a] at h'; omega
  · exact eq
  · have h' := Nat.mul_le_mul_right t (show b+1 ≤ a from t')
    rw [Nat.succ_mul b] at h'; omega

theorem match_spots (A : w.Spot i y 0 c p) (B : w.Spot i y (w.s.G i) e q) :
    c = m+1 ∧ w.s.N i ≤ y + 115*w.s.U i ∧ y ≤ w.s.N i+16*w.s.U i := by
  obtain ⟨pc,_,_,a,b⟩ := A
  simp only [mul_zero,add_zero] at a b
  obtain ⟨_,em,qm,r,t⟩ := B
  have h1 := Nat.mul_le_mul_right (w.s.G i) em
  have h2 := Nat.mul_le_mul_right (w.s.G i) (show q ≤ m+1 by omega)
  have u := w.s.upos i
  have ug := w.s.ug i
  have g := w.s.deq i
  have bound : (m+1)*w.s.G i+131*w.s.U i < w.s.D i := by
    rw [Nat.add_mul,one_mul]; omega
  have same : c = e := equal_coeff bound (by omega) (by omega)
  subst e
  have qeq : c = q := equal_coeff (show 131*w.s.U i < w.s.G i by omega)
    (by omega) (by omega)
  have he : c = m+1 := by omega
  rw [he] at a b
  exact ⟨he,a,b⟩

theorem sum_wave (i : ℕ) (f : Fin (m+1) → ℕ)
    (h : ∀ l ∈ rest m, Near (turn m) (wave (w.θ i) (f l)) 0 (slit m 1)) :
    Near (turn m) (wave (w.θ i) (∑ l ∈ rest m, f l)) 0 (1/100) := by
  have e := Near.sum_const (rest m) (f := fun l => wave (w.θ i) (f l)) 0 (slit m 1) h
  rw [rest_size,mul_zero,← wave_sum] at e
  exact e.mono (slit_mul (by norm_num) _)

theorem zone_phase (f : Fin (m+1) → ℕ) (h : ∀ l, w.ZoneAt i u l (f l))
    (e : ∑ l, f l = y + anchor u) :
    ¬ Near (turn m) (w.phase i y) (peak m) (3/20) := by
  intro a
  have free (l) (hl : l ∈ rest m) : Near (turn m) (wave (w.θ i) (f l)) 0 (slit m 1) := by
    have t := h l
    rw [ZoneAt,if_neg (mem_erase.mp hl).1] at t
    exact t.2.2
  have s := w.sum_wave i f free
  have t := h 0
  rw [ZoneAt,if_pos rfl] at t
  have g := congrArg (wave (w.θ i)) ((rest_sum f).trans e)
  rw [wave_add,wave_add] at g
  apply t.2.2
  have eq : w.phase i (f 0) - wave (w.θ i) (anchor u) =
      w.phase i y - wave (w.θ i) (∑ l ∈ rest m, f l) := by unfold phase; linarith
  rw [eq]
  have c := a.sub s
  rw [sub_zero] at c
  exact c.mono (by norm_num)

theorem sealed_loc (hs : w.layout.Sealed y)
    (lo : w.s.U i ≤ 2*y) (hi : y ≤ w.s.U (i+1)) :
    w.s.N i ≤ y+115*w.s.U i ∧ y ≤ w.s.N i+16*w.s.U i ∧
    ¬Near (turn m) (w.phase i y) (peak m) (3/20) := by
  obtain ⟨u,a,f,h,e⟩ := hs false
  obtain ⟨v,b,f',h',e'⟩ := hs true
  obtain ⟨c,p,x,full⟩ := w.spot f h e lo hi
  obtain ⟨d,q,z,_⟩ := w.spot f' h' e' lo hi
  simp only [bias,a,Bool.false_eq_true,if_false] at x
  simp only [bias,b,if_true] at z
  obtain ⟨eq,l,r⟩ := w.match_spots x z
  exact ⟨l,r,w.zone_phase f (full eq) e⟩

end World

end
end RichBasis.Wide
