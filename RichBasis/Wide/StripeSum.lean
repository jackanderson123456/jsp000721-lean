import RichBasis.Wide.Set

/-!
# Sums of the distinguished arms
-/

namespace RichBasis.Wide

open Finset Filter Powers
noncomputable section
variable {m : ℕ}

open Size
open scoped Classical

namespace World
variable (w : World m)

variable {i x y : ℕ}

theorem confined {f : Fin m → ℕ} (st : ∀ j, w.Stripe j (f j))
    (lo : w.s.N i ≤ (∑ j, f j)+78*w.s.U i)
    (hi : (∑ j, f j) ≤ w.s.N i+9*w.s.U i) :
    ∀ j, w.Pattern i j (f j) := by
  have h := w.P.hm
  have u := w.s.upos i
  have or (j) :
      m*f j+100*(m*w.s.U i) ≤ w.s.N i ∨
      (m*f j ≤ w.s.N i+20*w.s.U i ∧ w.Pattern i j (f j)) := by
    have a : f j ≤ ∑ k, f k := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)
    rcases st j i with e|b|c
    · exact .inl e
    · omega
    · exact .inr c
  have top (j) : m*f j ≤ w.s.N i+20*w.s.U i := by rcases or j with l|r <;> omega
  intro j
  rcases or j with a|b
  · have t := sum_le_sum (s := univ.erase j) fun k _ => top k
    rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,smul_eq_mul] at t
    have e := sum_erase_add univ (fun k => m*f k) (mem_univ j)
    rw [← mul_sum univ] at e
    have eu : (m-1)*(w.s.N i+20*w.s.U i)+(w.s.N i+20*w.s.U i) =
        m*(w.s.N i+20*w.s.U i) := by rw [← Nat.succ_mul,show (m-1).succ=m by omega]
    have ml := Nat.mul_le_mul_left m lo
    have p := Nat.mul_pos (show 0 < m by omega) u
    rw [Nat.mul_add m, Nat.mul_left_comm m 20] at eu
    rw [Nat.mul_add m, Nat.mul_left_comm m 78] at ml
    omega
  · exact b.2

theorem radius_sum (i : ℕ) :
    ∑ j, w.radiusAt i j ≤ 11*w.P.radius i/10 := by
  have g : ∀ j, w.radiusAt i j ≤
      (if j = w.pivot then w.P.radius i else 0) + slit m (w.P.radius i) := by
    intro j
    unfold radiusAt
    split <;> linarith [slit_pos (w.P.radius_pos i) m]
  have h := sum_le_sum (s := univ) fun j _ => g j
  rw [sum_add_distrib,sum_ite_eq',if_pos (mem_univ _),sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul] at h
  linarith [slit_mul (w.P.radius_pos i).le m,w.P.radius_pos i]

theorem radius_nonneg (i : ℕ) (j : Fin m) : 0 ≤ w.radiusAt i j := by
  unfold radiusAt
  split
  · exact (w.P.radius_pos i).le
  · exact (slit_pos (w.P.radius_pos i) m).le

theorem radius_small (i : ℕ) (j : Fin m) : w.radiusAt i j ≤ 1 := by
  unfold radiusAt
  split <;> linarith [w.P.radius_le i,slit_le (w.P.radius_pos i).le m]

def Spectrum (m : ℕ) (r a : ℝ) : Prop :=
  ∃ z, Near (turn m) a z 0 ∧
    ((-(11*r/10) ≤ z ∧ z ≤ 11*r/10) ∨ (90*(m:ℝ) ≤ z ∧ z ≤ peak m + m))

theorem spectrum (h : w.layout.Red y)
    (lo : w.s.N i ≤ y+78*w.s.U i) (hi : y ≤ w.s.N i+9*w.s.U i) :
    Spectrum m (w.P.radius i) (w.phase i y) := by
  obtain ⟨f,rfl,hf⟩ := h
  have ha := w.confined hf lo hi
  have hm := real_m w.P.hm
  have hubm := hub_large w.P.hm
  have cut := w.P.radius_le i
  have sum := w.radius_sum i
  have q (j) : ∃ b, Near (turn m) (w.coord i j (f j)) b 0 ∧
      ((-w.radiusAt i j ≤ b ∧ b ≤ w.radiusAt i j) ∨ (hub m-1 ≤ b ∧ b ≤ hub m+1)) := by
    rcases ha j with r|r
    · obtain ⟨t,a,b,c⟩ := r.lift
      exact ⟨t,c,.inl ⟨by linarith,by linarith⟩⟩
    · obtain ⟨t,a,b,c⟩ := r.lift
      exact ⟨t,c,.inr ⟨a,b⟩⟩
  choose b hb ht using q
  refine ⟨∑ j, b j,?_,?_⟩
  · have e := Near.sum univ (f := fun j => w.coord i j (f j)) (g := b)
      (r := fun _ => (0:ℝ)) (fun j _ => hb j)
    rwa [w.sum_coord,sum_const_zero] at e
  by_cases small : ∀ j, -w.radiusAt i j ≤ b j ∧ b j ≤ w.radiusAt i j
  · left
    have u := sum_le_sum (s := univ) fun j _ => (small j).1
    have v := sum_le_sum (s := univ) fun j _ => (small j).2
    rw [sum_neg_distrib] at u
    constructor <;> linarith
  right
  obtain ⟨j,hj⟩ := not_forall.mp small
  have r := (ht j).resolve_left hj
  have l (k) : 0 ≤ b k + w.radiusAt i k := by
    rcases ht k with t|t <;> linarith [(w.radius_nonneg i k)]
  have a := single_le_sum (s := univ) (f := fun k => b k + w.radiusAt i k)
    (fun k _ => l k) (mem_univ j)
  rw [sum_add_distrib] at a
  have t : ∀ k, b k ≤ hub m+1 := by
    intro k; rcases ht k with g|g <;> linarith [w.radius_small i k]
  have u := sum_le_sum (s := univ) fun k _ => t k
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at u
  constructor
  · unfold hub at r; linarith [w.radius_nonneg i j]
  · unfold peak; linarith

theorem test_phase (h : w.layout.Red (w.target i-x)) (le : x ≤ 60*w.s.U i) :
    Candidate m (w.P.radius i) (wave (w.θ i) x) := by
  have := w.target_spec i
  have := w.s.large i
  have := w.s.vu i
  have := w.s.un i
  obtain ⟨z,t,a⟩ := w.spectrum (i := i) h (by omega) (by omega)
  rw [w.phase_sub i (by omega),phase,sub_self] at t
  have b := (Near.zero _).sub t
  rw [zero_sub,neg_sub,sub_zero,zero_sub,zero_add] at b
  rcases a with ⟨l,u⟩|⟨l,u⟩
  · exact .inl (b.move (by linarith) (by linarith))
  · exact .inr ⟨z,l,u,b⟩

end World

end
end RichBasis.Wide
