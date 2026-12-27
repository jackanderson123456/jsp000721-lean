import RichBasis.Threshold.Screen

/-!
# Bounding the choices lost at one step

Every surviving subfamily still consists of representations of the same
target. Thus the two-position bound is uniform in all earlier choices.
-/

namespace RichBasis.Threshold

open Finset ComplexConjugate
noncomputable section

open scoped Classical

variable {h k p : ℕ} {M : Type} [NeZero p]

namespace Screen

variable (D : Screen h M) (C : Arc h) (F : ℕ → Finset (Tuple h))

def size (n : ℕ) (j : Job h k M) : ℕ := (D.gate j).test.scale * (n+1)^(h-2)

def limit (C : Arc h) (k : ℕ) (M : Type) [Fintype M] :=
  (factor h C.L) ^ (Fintype.card (Kind h M) * overlap h k)

def margin (j : Job h k M) (t : Pattern h k) (n : ℕ) :=
  (probes (positions D.first j t) C.L).sup fun e =>
    let d := difference (D.gate j).test.stat e.1 e.2
    (F n).sup fun x => (F n).sup fun y => (d x - d y).natAbs

variable {D C F} {s : Finset (Tuple h)} {n : ℕ} {t : Pattern h k}
  {j : Job h k M} {U : Finset (Job h k M)} {B : ℝ}

private theorem sup_bound {I X : Type} (s : Finset I) (V : Finset X) (f : I → X → X → ℕ)
    (p : ℕ) (big : (s.sup fun i => V.sup fun x => V.sup fun y => f i x y) < p)
    {i : I} (hi : i ∈ s) {x y : X} (hx : x ∈ V) (hy : y ∈ V) : f i x y < p := by
  have a := le_sup (f := f i x) hy
  have b := le_sup (f := fun x => V.sup (f i x)) hx
  have c := le_sup (f := fun i => V.sup fun x => V.sup (f i x)) hi
  exact lt_of_le_of_lt ((a.trans b).trans c) big

omit [NeZero p] in
theorem spacing (ts : Sums (F n) n) (sub : s ⊆ F n) (big : D.margin C F j t n < p) :
    Spread s (D.gate j).test.stat (positions D.first j t) C.L p (D.size n j) := by
  constructor
  · intro e he x hx y hy
    exact sup_bound (probes (positions D.first j t) C.L) (F n) (fun u x y =>
      let d := difference (D.gate j).test.stat u.1 u.2
      (d x - d y).natAbs) p big he (sub hx) (sub hy)
  · intro e he x _
    obtain ⟨b,hb⟩ := skipped D.first j t
    exact Nat.cast_le.mpr ((D.gate j).test.fiber_bound (ts.subset sub) hb he _)

def lostAt (D : Screen h M) (C : Arc h) (s : Finset (Tuple h)) (n : ℕ)
    (j : Job h k M) (t : Pattern h k) (p : ℕ) [NeZero p] : Finset (ZMod p) :=
  univ.filter fun a => factor h C.L * ((s.filter (D.view C j t n a)).card:ℝ) < s.card

theorem few_at (ts : Sums (F n) n) (sub : s ⊆ F n) (big : D.margin C F j t n < p)
    (act : (D.gate j).cutoff ≤ n) :
    ((D.lostAt C s n j t p).card:ℝ) * s.card ≤ cost h C.L * D.size n j * p := by
  have hw : 8 * (2/C.σ)^2 * (Fintype.card (Fin h):ℝ) ≤ C.L := by
    rw [Fintype.card_fin]
    exact (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.le_succ h)) (by positivity)).trans C.width
  have u := few_misses (by positivity) (spacing ts sub big) C.unit C.pos C.one hw
  simpa only [lostAt,Fintype.card_fin,view,act,true_implies] using u

def Thick (D : Screen h M) (C : Arc h) (F : ℕ → Finset (Tuple h)) [Fintype M]
    (B : ℝ) (n : ℕ) (j : Job h k M) : Prop :=
  (D.gate j).cutoff ≤ n →
  limit C k M * (B * (k:ℝ)^h * (cost h C.L * D.size n j)) ≤ (F n).card

theorem few_scaled [Fintype M] (ts : Sums (F n) n) (b : 1 ≤ B)
    (sub : s ⊆ F n) (big : D.margin C F j t n < p)
    (thick : D.Thick C F B n j)
    (rich : ((F n).card:ℝ) ≤ (factor h C.L)^takes t U * s.card) :
    ((D.lostAt C s n j t p).card:ℝ) * B * (k:ℝ)^h ≤ p := by
  have af := factor_ge (d := h) C.one
  have ab : 0 < factor h C.L := lt_of_lt_of_le zero_lt_one af
  have bp : 0 < B := lt_of_lt_of_le zero_lt_one b
  by_cases active : (D.gate j).cutoff ≤ n
  · have bd := few_at ts sub big active
    have large : B * (k:ℝ)^h * (cost h C.L * D.size n j) ≤ (s.card:ℝ) := by
      apply le_of_mul_le_mul_left _ (show 0 < limit C k M by unfold limit; positivity)
      exact (thick active).trans (rich.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ af (touches_bound U t)) (by positivity)))
    have mp : 0 < cost h C.L * D.size n j := by
      have z := (D.gate j).test.pos
      have c := cost_pos (d := h) C.one
      unfold size
      positivity
    apply le_of_mul_le_mul_right _ mp
    calc
      _ = ((D.lostAt C s n j t p).card:ℝ) *
          (B * (k:ℝ)^h * (cost h C.L * D.size n j)) := by ring
      _ ≤ ((D.lostAt C s n j t p).card:ℝ) * s.card :=
        mul_le_mul_of_nonneg_left large (by positivity)
      _ ≤ _ := bd.trans (by rw [mul_comm (cost h C.L * _)])
  · have em : D.lostAt C s n j t p = ∅ := by
      apply eq_empty_of_forall_notMem
      intro a ha
      have h := (mem_filter.mp ha).2
      have e : s.filter (D.view C j t n a) = s :=
        filter_true_of_mem (fun _ _ e => (active e).elim)
      rw [e] at h
      exact (not_lt_of_ge (le_mul_of_one_le_left (Nat.cast_nonneg _) af)) h
    rw [em,card_empty,Nat.cast_zero,zero_mul,zero_mul]
    positivity

theorem joint_rare (L : Pattern h k → Finset (ZMod p)) (b : 1 ≤ B) (hk : 1 ≤ k)
    (hL : ∀ t, ((L t).card:ℝ) * B * (k:ℝ)^h ≤ p) :
    ((univ.biUnion L).card:ℝ)*B ≤ Fintype.card (ZMod p) := by
  rw [ZMod.card]
  have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k from hk)
  apply le_of_mul_le_mul_right _ (pow_pos kp h)
  calc
    _ ≤ (↑(∑ t, (L t).card) : ℝ) * B * (k:ℝ)^h :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (card_biUnion_le (s := univ) (t := L))) (by linarith)) (by positivity)
    _ = ∑ t, ((L t).card:ℝ)*B*(k:ℝ)^h := by rw [Nat.cast_sum,sum_mul,sum_mul]
    _ ≤ ∑ _t : Pattern h k, (p:ℝ) := sum_le_sum (fun t _ => hL t)
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_univ,patterns_card,Nat.cast_pow,mul_comm]

end Screen

end
end RichBasis.Threshold
