import RichBasis.Threshold.Average

/-!
# Picking all multipliers

At each step a target may decline an unfavourable constraint. The
exponential bound limits these exceptions at every target, even when
the decision depends on the complete history.
-/

namespace RichBasis.Threshold

open Finset
open scoped Classical
noncomputable section

variable {J Ω : Type} [Fintype Ω] [DecidableEq J]

structure Scheme (J Ω : Type) where
  reward : J → Prop
  good : J → Ω → ℕ → Prop
  valid : Finset J → (J → Ω) → Finset J → ℕ → Prop

namespace Scheme

variable (S : Scheme J Ω)

def trials (U : Finset J) := (U.filter S.reward).card

def wins (U : Finset J) (f : J → Ω) (n : ℕ) :=
  (U.filter fun j => S.reward j ∧ S.good j (f j) n).card

def score (B C : ℝ) (U : Finset J) (f : J → Ω) (E : Finset J) (n : ℕ) :=
  B ^ E.card / 2 ^ U.card + gain C ^ S.trials U / 2 ^ S.wins U f n

def mark (j : J) (E : Finset J) (P : Ω → Prop) (a : Ω) :=
  if P a then insert j E else E

variable {B C : ℝ} {U : Finset J} {j : J} {E : Finset J}
  {n : ℕ} {f : J → Ω}

omit [Fintype Ω] in
theorem mark_card (hj : j ∉ U) (he : E ⊆ U) (P : Ω → Prop) (a : Ω) :
    (mark j E P a).card = if P a then E.card+1 else E.card := by
  have e : j ∉ E := fun h => hj (he h)
  by_cases z : P a <;> simp [mark,z,e]

omit [Fintype Ω] in
theorem trials_update (hj : j ∉ U) :
    S.trials (insert j U) = if S.reward j then S.trials U+1 else S.trials U := by
  unfold trials
  rw [filter_insert]
  split_ifs
  · rw [card_insert_of_notMem (by simp [hj])]
  · rfl

omit [Fintype Ω] in
theorem wins_update (hj : j ∉ U) (f : J → Ω) (a : Ω) (n : ℕ) :
    S.wins (insert j U) (Function.update f j a) n =
      if S.reward j ∧ S.good j a n then S.wins U f n+1 else S.wins U f n := by
  unfold wins
  have e : U.filter (fun i => S.reward i ∧ S.good i (Function.update f j a i) n) =
      U.filter (fun i => S.reward i ∧ S.good i (f i) n) := by
    apply filter_congr
    intro i hi
    rw [Function.update_of_ne (show i ≠ j by rintro rfl; contradiction)]
  rw [filter_insert,Function.update_self,e]
  split_ifs
  · rw [card_insert_of_notMem (by simp [hj])]
  · rfl

theorem score_step (b : 1 ≤ B) (c : 1 ≤ C) (hj : j ∉ U) (he : E ⊆ U)
    {P : Ω → Prop} (rare : ((univ.filter P).card:ℝ)*B ≤ Fintype.card Ω)
    (freq : S.reward j → (Fintype.card Ω:ℝ) ≤ C *
      (univ.filter fun a => S.good j a n).card) :
    ∑ a : Ω, S.score B C (insert j U) (Function.update f j a) (mark j E P a) n ≤
      (Fintype.card Ω:ℝ) * S.score B C U f E n := by
  simp only [score,mark_card hj he,card_insert_of_notMem hj,
    S.trials_update hj,S.wins_update hj]
  rw [sum_add_distrib,mul_add]
  apply add_le_add (penalty_step b rare E.card U.card)
  by_cases r : S.reward j
  · simp only [r,true_and]
    exact gain_step c (freq r) _ _
  · simp only [r,false_and,if_false,sum_const,card_univ,nsmul_eq_mul,le_refl]

structure CanPick (B C : ℝ) (V : Finset ℕ) : Prop where
  b : 1 ≤ B
  c : 1 ≤ C
  start : ∀ f n, n ∈ V → S.valid ∅ f ∅ n
  freq : ∀ j, S.reward j → ∀ n ∈ V, (Fintype.card Ω:ℝ) ≤ C *
    (univ.filter fun a => S.good j a n).card
  step : ∀ (j : J) (U : Finset J), j ∉ U → ∀ f E n, n ∈ V → S.valid U f E n →
    ∃ P : Ω → Prop, ((univ.filter P).card:ℝ)*B ≤ Fintype.card Ω ∧
      ∀ a, S.valid (insert j U) (Function.update f j a) (mark j E P a) n

variable {S} {V : Finset ℕ}

theorem CanPick.build [Nonempty Ω] (ok : S.CanPick B C V) (U : Finset J) :
    ∃ (f : J → Ω) (E : ℕ → Finset J),
      (∀ n ∈ V, E n ⊆ U ∧ S.valid U f (E n) n) ∧
      ∑ n ∈ V, S.score B C U f (E n) n ≤ 2 * V.card := by
  induction U using Finset.induction_on with
  | empty =>
    let f := fun _ : J => Classical.arbitrary Ω
    refine ⟨f,fun _ => ∅,fun n hn => ⟨empty_subset _,ok.start f n hn⟩,?_⟩
    norm_num [score,trials,wins,mul_comm]
  | @insert j U hj ih =>
    obtain ⟨f,E,h,bd⟩ := ih
    have ex (n : ℕ) : ∃ P : Ω → Prop, n ∈ V →
        ((univ.filter P).card:ℝ)*B ≤ Fintype.card Ω ∧
        ∀ a, S.valid (insert j U) (Function.update f j a) (mark j (E n) P a) n := by
      by_cases hn : n ∈ V
      · obtain ⟨P,hP⟩ := ok.step j U hj f (E n) n hn (h n hn).2
        exact ⟨P,fun _ => hP⟩
      · exact ⟨fun _ => False,fun hv => (hn hv).elim⟩
    choose P hP using ex
    let next := fun a n =>
      S.score B C (insert j U) (Function.update f j a) (mark j (E n) (P n) a) n
    have hav : ∀ n ∈ V, ∑ a, next a n ≤
        (Fintype.card Ω:ℝ) * S.score B C U f (E n) n :=
      fun n hn => S.score_step ok.b ok.c hj (h n hn).1 (hP n hn).1
        (fun hr => ok.freq j hr n hn)
    obtain ⟨a,ha⟩ := good_choice V next (fun n => S.score B C U f (E n) n) hav
    refine ⟨Function.update f j a,fun n => mark j (E n) (P n) a,?_,ha.trans bd⟩
    intro n hn
    refine ⟨?_,(hP n hn).2 a⟩
    have e := h n hn
    change mark j (E n) (P n) a ⊆ insert j U
    unfold mark
    split_ifs
    · exact insert_subset_insert j e.1
    · exact e.1.trans (subset_insert _ _)

theorem CanPick.select [Nonempty Ω] (ok : S.CanPick B C V) (U : Finset J)
    (H W : ℕ) (hl : 2 * (V.card:ℝ) * 2^U.card < B^H)
    (hw : 2 * (V.card:ℝ) * 2^W < gain C ^ S.trials U) :
    ∃ (f : J → Ω) (E : ℕ → Finset J), ∀ n ∈ V,
      S.valid U f (E n) n ∧ (E n).card < H ∧ W < S.wins U f n := by
  obtain ⟨f,E,h,bd⟩ := ok.build U
  refine ⟨f,E,fun n hn => ⟨(h n hn).2,?_⟩⟩
  have hb : 0 < B := lt_of_lt_of_le (by norm_num) ok.b
  have hc : 0 < gain C := lt_trans (by norm_num) (gain_gt (by linarith [ok.c]))
  have h₁ := (single_le_sum (s := V) (f := fun m => S.score B C U f (E m) m)
    (fun _ _ => by unfold score; positivity) hn).trans bd
  unfold score at h₁
  have l := (div_le_iff₀ (by positivity : (0:ℝ)<2^U.card)).mp
    ((le_add_of_nonneg_right (by positivity)).trans h₁)
  have w := (div_le_iff₀ (by positivity : (0:ℝ)<2^S.wins U f n)).mp
    ((le_add_of_nonneg_left (by positivity)).trans h₁)
  constructor
  · by_contra! e
    exact (not_le_of_gt hl) ((pow_le_pow_right₀ ok.b e).trans l)
  · by_contra! e
    exact (not_le_of_gt hw) (w.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) e) (by positivity)))

end Scheme

end
end RichBasis.Threshold
