import RichBasis.Threshold.Patterns
import RichBasis.Threshold.Products
import RichBasis.Threshold.Engine

/-!
# The finite selection problem
-/

namespace RichBasis.Threshold

open Finset ComplexConjugate
noncomputable section

open scoped Classical

/-- Below the cutoff a gate is never imposed. -/
structure Gate where
  cutoff : ℕ
  test : Test

structure Screen (h : ℕ) (M : Type) where
  first : Fin h
  y : ℕ
  aux : M → Gate

variable {h k p : ℕ} {M : Type} [NeZero p]

def direct (h y : ℕ) (hh : 0 < h) : Test := ⟨1,h,y,by decide,hh⟩

theorem direct_eval {y : ℕ} (hh : 0 < h) (x : ℕ) :
    (direct h y hh).atValue x = (h:ℤ) * x - y := by
  simp [direct,Test.atValue]

theorem direct_sum {y : ℕ} (hh : 0 < h) (x : Tuple h) :
    ∑ i, (direct h y hh).atValue (x i) =
      (h:ℤ) * ((∑ i, x i : ℕ) - (y:ℤ)) := by
  simp_rw [direct_eval]
  rw [sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_sum,mul_sub]

namespace Screen

variable (D : Screen h M) (C : Arc h)

include D in
theorem pos : 0 < h := lt_of_le_of_lt (Nat.zero_le D.first.val) D.first.isLt

def gate (j : Job h k M) : Gate :=
  match j.1 with
  | none => ⟨0,direct h D.y D.pos⟩
  | some (_,m) => D.aux m

def center (n : ℕ) := (h:ℤ) * ((n:ℤ) - D.y)

def view (j : Job h k M) (t : Pattern h k) (n : ℕ) (a : ZMod p) (x : Tuple h) : Prop :=
  (D.gate j).cutoff ≤ n →
    hits (positions D.first j t) C.σ C.c a (D.gate j).test.stat x

def allowed (f : Job h k M → ZMod p) (x : ℕ) : Prop :=
  ∃ l : Shade h k, ∀ j, reads j l → (D.gate j).cutoff ≤ x →
    C.accepts (f j) ((D.gate j).test.atValue x)

def takes (t : Pattern h k) (U : Finset (Job h k M)) :=
  (U.filter fun j => shares j.2 t).card

def valid (F : ℕ → Finset (Tuple h)) (U : Finset (Job h k M))
    (f : Job h k M → ZMod p) (E : Finset (Job h k M)) (n : ℕ) : Prop :=
  ∀ t : Pattern h k, ∃ s ⊆ F n,
    ((F n).card:ℝ) ≤ (factor h C.L)^takes t U * s.card ∧
    ∀ x ∈ s, ∀ j ∈ U, j ∉ E → D.view C j t n (f j) x

def scheme (F : ℕ → Finset (Tuple h)) (k p : ℕ) [NeZero p] :
    Scheme (Job h k M) (ZMod p) where
  reward j := j.1 = none
  good _ a n := ‖wave a (D.center n) - C.c^h‖ < C.σ
  valid := D.valid C F

theorem initial (F : ℕ → Finset (Tuple h)) (f : Job h k M → ZMod p) (n : ℕ) :
    D.valid C F ∅ f ∅ n := by
  intro t
  exact ⟨F n,Subset.rfl,by simp [takes],by simp⟩

theorem main_freq {n : ℕ} (ne : n ≠ D.y) (big : C.L * (D.center n).natAbs < p) :
    (Fintype.card (ZMod p) : ℝ) ≤ factor 1 C.L *
      ((univ.filter fun a : ZMod p => ‖wave a (D.center n) - C.c^h‖ < C.σ).card:ℝ) := by
  rw [ZMod.card]
  have h₁ : (1:ℝ) ≤ ((h+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos _
  have h₂ := (le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ 8 * (2/C.σ)^2) h₁).trans C.width
  apply favorable (by simp [norm_pow,C.unit]) C.pos C.one h₂ _ big
  exact mul_ne_zero (by exact_mod_cast D.pos.ne') (by omega)

theorem main_trials [Fintype M] (F : ℕ → Finset (Tuple h)) (k p : ℕ) [NeZero p] :
    (D.scheme C F k p).trials univ = k^h := by
  have form : (univ : Finset (Job h k M)).filter (D.scheme C F k p).reward =
      ({none} : Finset (Kind h M)) ×ˢ (univ : Finset (Pattern h k)) := by
    ext j
    rw [mem_product,mem_filter,mem_singleton]
    change (j ∈ univ ∧ j.1 = none) ↔ _
    simp
  rw [Scheme.trials,form,card_product,card_singleton,card_univ,patterns_card,one_mul]

variable {D C} {F : ℕ → Finset (Tuple h)} {n : ℕ}
  {U E : Finset (Job h k M)} {j : Job h k M} {f : Job h k M → ZMod p}

theorem view_vacuous {t : Pattern h k} (ns : ¬ shares j.2 t)
    (a : ZMod p) (x : Tuple h) : D.view C j t n a x := by
  intro _
  rw [positions_empty ns]
  simp [hits]

theorem advance (hj : j ∉ U) (a : ZMod p) (P : ZMod p → Prop)
    (enough : ∀ t : Pattern h k, ∃ s ⊆ F n,
      ((F n).card:ℝ) ≤ (factor h C.L)^takes t U * s.card ∧
      (∀ x ∈ s, ∀ i ∈ U, i ∉ E → D.view C i t n (f i) x) ∧
      (¬ P a → (s.card:ℝ) ≤ factor h C.L * ((s.filter (D.view C j t n a)).card:ℝ))) :
    D.valid C F (insert j U) (Function.update f j a) (Scheme.mark j E P a) n := by
  intro t
  have af := factor_ge (d := h) C.one
  have ap : 0 < factor h C.L := lt_of_lt_of_le zero_lt_one af
  obtain ⟨s,sub,b,works,surv⟩ := enough t
  have old (x) (hx : x ∈ s) (i) (hi : i ∈ U) (ne : i ∉ Scheme.mark j E P a) :
      D.view C i t n (Function.update f j a i) x := by
    rw [Function.update_of_ne (by rintro rfl; contradiction : i ≠ j)]
    apply works x hx i hi
    intro g
    apply ne
    unfold Scheme.mark
    split_ifs
    · exact mem_insert_of_mem g
    · exact g
  by_cases z : shares j.2 t ∧ ¬ P a
  · have e : takes t (insert j U) = takes t U + 1 := by
      unfold takes
      rw [filter_insert,if_pos z.1,card_insert_of_notMem (by simp [hj])]
    refine ⟨s.filter (D.view C j t n a),(filter_subset _ _).trans sub,?_,?_⟩
    · rw [e,pow_succ,mul_assoc]
      exact b.trans (mul_le_mul_of_nonneg_left (surv z.2) (by positivity))
    · intro x hx i hi ne
      rcases mem_insert.mp hi with eq|hi
      · subst i; rw [Function.update_self]; exact (mem_filter.mp hx).2
      · exact old x (mem_filter.mp hx).1 i hi ne
  · have e : takes t U ≤ takes t (insert j U) :=
      card_le_card (filter_subset_filter _ (subset_insert _ _))
    refine ⟨s,sub,b.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ af e) (by positivity)),?_⟩
    intro x hx i hi ne
    rcases mem_insert.mp hi with eq|hi
    · subst i
      have np : ¬ P a := fun d => ne (by simp [Scheme.mark,d])
      exact view_vacuous (fun h => z ⟨h,np⟩) _ _
    · exact old x hx i hi ne

end Screen

end
end RichBasis.Threshold
