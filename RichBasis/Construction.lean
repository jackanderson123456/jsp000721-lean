import RichBasis.Schedule
import RichBasis.Forcing
import RichBasis.Coverage
import RichBasis.Basis

/-!
# The construction with arbitrary loss
-/

namespace RichBasis

open Filter

namespace Schedule

variable {k : ℕ} {g : ℕ → ℕ} (u : Schedule k g)

theorem necessary (B : Set ℕ) (hB : B ⊆ u.set) (hb : Basis B (k+2)) :
    (u.set \ B).Finite := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hb
  refine (Set.finite_Iio (5+N)).subset ?_
  rintro x ⟨hx,hx'⟩
  change x < 5+N
  by_contra! he
  let i := x-5
  have hs : (u.b i).s = x := by rw [u.test]; unfold i; omega
  have hy : N ≤ (u.b i).Y := by
    have := (u.b i).sp; have := (u.b i).py; omega
  obtain ⟨T,hm,hc,hn⟩ := hN _ hy
  have ht := ((u.fits i).forces (by rwa [hs]) T (fun a ha => hB (hm a ha)) hc hn).1
  rw [hs] at ht
  exact hx' (hm x ht)

theorem order : ¬ Basis u.set (k+2-1) := by
  intro hb
  obtain ⟨N,hN⟩ := eventually_atTop.mp hb
  -- A large tested element belonging to the set is supplied by the
  -- unrestricted interval right after block N.
  let x := (u.b N).Y + 1
  have hx : x ∈ u.set := (u.fits N).tail (Nat.lt_succ_self _)
    (Nat.le_mul_of_pos_left _ (by have := C_ge k; omega))
  have hx' : 5+N ≤ x := by
    have := u.test N; have := (u.b N).sp; have := (u.b N).py
    unfold x
    omega
  let i := x-5
  have hs : (u.b i).s = x := by rw [u.test]; unfold i; omega
  have hy : N ≤ (u.b i).Y := by have := (u.b i).sp; have := (u.b i).py; omega
  obtain ⟨T,hm,hc,hn⟩ := hN _ hy
  have he := ((u.fits i).forces (by rwa [hs]) T hm (by omega) hn).2
  omega

theorem quantitative (hg : Tendsto g atTop atTop)
    (B : Set ℕ) (hb : (u.set \ B).Finite) :
    ∀ᶠ n : ℕ in atTop, n^k ≤ g n * (reps B (k+2) n).card := by
  obtain ⟨r,hr⟩ := hb.bddAbove
  apply ((eventually_gt_atTop (C k * ((u.b r).P+1))).and
    (tendsto_atTop.mp hg ((2*C k)^k))).mono
  rintro n ⟨hn,hn'⟩
  obtain ⟨i,hi,h₁,h₂⟩ := u.locate hn
  refine ((u.fits i).count (u.ready i) h₁ h₂ hn').trans
    (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  intro S hS
  obtain ⟨hc,hm,hs⟩ := mem_reps.mp hS
  refine mem_reps.mpr ⟨hc,?_,hs⟩
  intro x hx
  obtain ⟨ha,hu⟩ := hm x hx
  by_contra he
  have hv : x ≤ r := hr (show x ∈ u.set \ B from ⟨ha,he⟩)
  have := u.test i
  omega

theorem robust (hg : Tendsto g atTop atTop) : Robust u.set (k+2) := by
  refine ⟨u.positive,u.order,u.necessary,?_⟩
  intro B hb
  apply ((u.quantitative hg B hb).and (eventually_gt_atTop 0)).mono
  rintro n ⟨hn,hp⟩
  apply Finset.card_pos.mp
  have : 0 < n^k := by positivity
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h, Nat.mul_zero] at hn
  omega

end Schedule

/-- Any divergent loss, however slow, is possible. All finite deletions
satisfy the same asymptotic lower bound, with their own starting point. -/
theorem arbitrary_loss (h : ℕ) (hh : 3 ≤ h) {g : ℕ → ℕ}
    (hg : Tendsto g atTop atTop) :
    ∃ A : Set ℕ, Robust A h ∧
      ∀ B : Set ℕ, (A \ B).Finite →
        ∀ᶠ n : ℕ in atTop, n^(h-2) ≤ g n * (reps B h n).card := by
  obtain ⟨u⟩ := Schedule.exists_schedule (k := h-2) (by omega) hg
  refine ⟨u.set,?_,?_⟩
  · simpa only [Nat.sub_add_cancel (by omega : 2 ≤ h)] using u.robust hg
  · intro B hb
    simpa only [Nat.sub_add_cancel (by omega : 2 ≤ h)] using u.quantitative hg B hb

end RichBasis
