import RichBasis.Linear.Minimal
import RichBasis.Linear.TripleCount
import RichBasis.Endpoint

/-!
# At the linear scale a subbasis need not contain any minimal one

A single basis of positive integers has linearly many unordered
distinct-term triples everywhere in the tail. It necessarily permits an
infinite deletion, but *every* subbasis admits further deletions. The
test sequence witnesses a common summand and a matching linear upper
bound, even for the count allowing repetitions and fewer summands.
-/

namespace RichBasis.Linear

open Filter Finset

theorem positive : 0 ∉ A := fun h => (Nat.lt_irrefl 0) h.2

theorem progression (i : ℕ) : 208+377*i ∈ A ∧ 354+377*i ∈ A := by
  constructor
  · exact wing_mem (t := 12) (by decide) (jump _ _).1 (jump _ _).2 (by simp)
  · exact wing_mem (t := 13) (by decide) (jump _ _).1 (jump _ _).2 (by simp)

theorem all_test_reps (j : ℕ) {T : Multiset ℕ} (h : T ∈ allReps A 3 (test j)) :
    pin j ∈ T ∧ T.card = 3 := by
  obtain ⟨hm,hc,hs⟩ := mem_allReps.mp h
  have s : {x | x ∈ T} ⊆ A := fun x hx => hm x hx
  have b := padded_inside s
  have f : T.card = 3 := by
    by_contra ne
    exact no_short hm (by omega) hs (test_data j).1 (test_data j).2
  have h' := decode (B := insert 0 {x | x ∈ T}) (T := T)
    (fun _ hT => Set.mem_insert_of_mem _ hT) f hs
  exact ⟨(Set.mem_insert_iff.mp (test_forces b h')).resolve_left (pin_pos j),f⟩

/-- Encoding by the smaller of the two remaining summands. -/
theorem upper_test (j : ℕ) :
    (allReps A 3 (test j)).card ≤ (test j - pin j)/2 + 1 := by
  let d := test j - pin j
  let F (x : ℕ) : Multiset ℕ := {pin j, x, d-x}
  have sub : allReps A 3 (test j) ⊆ (range (d/2+1)).image F := by
    intro T h
    obtain ⟨p,c⟩ := all_test_reps j h
    have hs := (mem_allReps.mp h).2.2
    obtain ⟨U,rfl⟩ := Multiset.exists_cons_of_mem p
    rw [Multiset.card_cons] at c
    obtain ⟨x,y,rfl⟩ := Multiset.card_eq_two.mp (show U.card = 2 by omega)
    simp at hs
    have hd : d = x+y := by unfold d; omega
    rcases le_total x y with e|e
    · exact mem_image.mpr ⟨x,mem_range.mpr (by omega),
        by unfold F; rw [show d-x = y by omega]; rfl⟩
    · refine mem_image.mpr ⟨y,mem_range.mpr (by omega),?_⟩
      unfold F
      rw [show d-y = x by omega]
      change pin j ::ₘ y ::ₘ x ::ₘ 0 = pin j ::ₘ x ::ₘ y ::ₘ 0
      rw [Multiset.cons_swap y x]
  exact (card_le_card sub).trans (card_image_le.trans (card_range _).le)

theorem frequent_upper :
    ∃ᶠ n : ℕ in atTop, (allReps A 3 n).card ≤ n/2 + 1 := by
  intro hn
  obtain ⟨N,hN⟩ := eventually_atTop.mp hn
  have sp := scale_min N
  have u := upper_test N
  apply hN (test N) (by unfold test; omega)
  omega

theorem distinct : Distinct A 3 := by
  apply eventually_atTop.mpr
  refine ⟨400 * scale 1,fun n hn => Finset.card_pos.mp ?_⟩
  have := linear_bound hn
  have sp := scale_min 1
  omega

theorem real_lower :
    ∀ᶠ n : ℕ in atTop, (1 / 1600000000000 : ℝ) * n ≤ ((reps A 3 n).card : ℝ) := by
  apply eventually_atTop.mpr
  refine ⟨400 * scale 1,fun n hn => ?_⟩
  have h : (n : ℝ) ≤ 1600000000000 * ((reps A 3 n).card : ℝ) := by
    exact_mod_cast linear_bound hn
  linarith

theorem infinite_omission : ∃ B ⊆ A, (A \ B).Infinite ∧ Exact B 3 := by
  apply critical_distinct (h := 3) (by decide) (c := 1 / 1600000000000) (by norm_num)
  simpa only [show 3-2 = (1:ℕ) by decide,pow_one] using real_lower

end RichBasis.Linear

namespace RichBasis

open Filter

/-- Critical-scale counterexample at order three. The lower bound counts
unordered sets. Subbases in both conclusions allow repeated summands. -/
theorem linear_counterexample :
    ∃ A : Set ℕ, 0 ∉ A ∧ ¬ Basis A 2 ∧ Distinct A 3 ∧
      (∀ i : ℕ, 208+377*i ∈ A ∧ 354+377*i ∈ A) ∧
      (∀ᶠ n : ℕ in atTop, n ≤ 1600000000000 * (reps A 3 n).card) ∧
      (∃ᶠ n : ℕ in atTop, (allReps A 3 n).card ≤ n/2 + 1) ∧
      (∃ B ⊆ A, (A \ B).Infinite ∧ Exact B 3) ∧
      (¬ ∃ B ⊆ A, Minimal Basis B 3) ∧
      (¬ ∃ B ⊆ A, Minimal Exact B 3) :=
  ⟨Linear.A,Linear.positive,Linear.order_three,Linear.distinct,Linear.progression,
    eventually_atTop.mpr ⟨_,fun _ hn => Linear.linear_bound hn⟩,Linear.frequent_upper,
    Linear.infinite_omission,Linear.no_minimal,Linear.no_minimal_exact⟩

end RichBasis
