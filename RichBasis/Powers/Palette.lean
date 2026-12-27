import RichBasis.Powers.Digits
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# An additive complement with a distinguished point

On each axis `j` we choose a minimal complement of the unit vectors.
The point `rho j` has a private translate by *every* unit vector.
The rest of the complement avoids all short sums of unit vectors.
-/

namespace RichBasis.Powers

open Finset
noncomputable section
variable {m : ℕ}

def tip (j : Fin m) (c : Color m) : Coarse j := fun i =>
  if i = c then 1 else 0

def rho (j : Fin m) : Coarse j := m • tip j 0

@[simp] theorem tip_self (j : Fin m) (i : Color m) : tip j i i = 1 := if_pos rfl

theorem tip_off (j : Fin m) {i c : Color m} (h : i ≠ c) : tip j c i = 0 :=
  if_neg h

@[simp] theorem rho_zero (j : Fin m) : rho j 0 = m := by
  simp [rho]

theorem rho_off (j : Fin m) {i : Color m} (h : i ≠ 0) : rho j i = 0 := by
  simp [rho,tip_off j h]

/-- We use integer counts only below the modulus. -/
theorem read_eq {i : Cell m} {a b : ℕ} (ha : a ≤ m+5) (hb : b ≤ m+5)
    (e : (a : ZMod (prime i)) = b) : a = b := by
  have u := prime_large i
  simpa only [ZMod.val_natCast_of_lt (show a < prime i by omega),
    ZMod.val_natCast_of_lt (show b < prime i by omega)] using congrArg ZMod.val e

theorem read_ne_neg {i : Cell m} {a : ℕ} (ha : a ≤ m+1) :
    (a : ZMod (prime i)) ≠ -1 := by
  intro e
  have e' : ((a+1 : ℕ) : ZMod (prime i)) = ((0 : ℕ) : ZMod (prime i)) := by
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_zero,e,neg_add_cancel]
  have := read_eq (by omega) (by omega) e'
  omega

theorem tip_inj (j : Fin m) : Function.Injective (tip j) := by
  intro i c e
  by_contra h
  have he := congrFun e i
  rw [tip_self,tip_off j h] at he
  have : (1:ℕ) = 0 := read_eq (i := (j,.inl i)) (by omega) (by omega)
    (by rw [Nat.cast_one,Nat.cast_zero]; exact he)
  omega

private def Available {j : Fin m} (x : Coarse j) : Prop :=
  x = rho j ∨
  ((∃ i, x i = -1) ∨ (∃ i, ∀ t, t ≠ i → x t ≠ 0)) ∧
   ∀ i b, x + tip j i ≠ rho j + tip j b

private theorem rho_add_ne_neg (j : Fin m) (i c : Color m) :
    (rho j + tip j c) i ≠ -1 := by
  have h : (rho j + tip j c) i =
      (((if i = 0 then m else 0) + (if i = c then 1 else 0) : ℕ) :
        ZMod (prime (j,.inl i))) := by
    by_cases hi : i = 0 <;> by_cases hc : i = c <;>
      simp [Pi.add_apply,rho,tip,hi,hc]
  rw [h]
  exact read_ne_neg (by split <;> split <;> omega)

private theorem available_cover (j : Fin m) (r : Coarse j) :
    ∃ x, Available x ∧ ∃ c, x + tip j c = r := by
  by_cases h : ∃ c, r = rho j + tip j c
  · obtain ⟨c,rfl⟩ := h
    exact ⟨_,.inl rfl,c,rfl⟩
  by_cases hz : ∃ i, r i = 0
  · obtain ⟨i,hi⟩ := hz
    refine ⟨r - tip j i,.inr ⟨.inl ⟨i,by simp [hi]⟩,?_⟩,i,sub_add_cancel _ _⟩
    intro c b e
    by_cases hc : i = c
    · subst c
      exact h ⟨b,by rwa [sub_add_cancel] at e⟩
    have he := congrFun e i
    exact rho_add_ne_neg j i b (by rw [← he]; simp [hi,tip_off j hc])
  · push Not at hz
    refine ⟨r - tip j 0,.inr ⟨.inr ⟨0,?_⟩,?_⟩,0,sub_add_cancel _ _⟩
    · intro t ht
      simpa [tip_off j ht] using hz t
    · intro c b e
      have u : #{(0 : Color m),c,b} < #(univ : Finset (Color m)) := by
        rw [card_univ,Fintype.card_fin]
        have a := card_insert_le (0 : Color m) {c,b}
        have t := card_insert_le c {b}
        rw [card_singleton] at t
        omega
      obtain ⟨t,_,ht⟩ := exists_mem_notMem_of_card_lt_card u
      simp only [mem_insert,mem_singleton,not_or] at ht
      exact hz t (by
        simpa [tip_off j ht.1,tip_off j ht.2.1,tip_off j ht.2.2,rho_off j ht.1] using congrFun e t)

def Covers {j : Fin m} (s : Finset (Coarse j)) : Prop :=
  ∀ r : Coarse j, ∃ x ∈ s, ∃ c, x + tip j c = r

private theorem chosen (j : Fin m) :
    ∃ s : Finset (Coarse j), (∀ x ∈ s, Available x) ∧ Covers s ∧
      ∀ x ∈ s, ¬ Covers (s.erase x) := by
  classical
  let opts := univ.filter (fun s : Finset (Coarse j) => (∀ x ∈ s, Available x) ∧ Covers s)
  have hn : opts.Nonempty := by
    let s := univ.filter (@Available m j)
    refine ⟨s,mem_filter.mpr ⟨mem_univ _,fun x hx => (mem_filter.mp hx).2,?_⟩⟩
    intro r
    obtain ⟨x,hx,c,e⟩ := available_cover j r
    exact ⟨x,mem_filter.mpr ⟨mem_univ x,hx⟩,c,e⟩
  obtain ⟨s,hs,hmin⟩ := exists_min_image opts card hn
  obtain ⟨_,hv,hc⟩ := mem_filter.mp hs
  refine ⟨s,hv,hc,fun x hx e => ?_⟩
  exact (card_erase_lt_of_mem hx).not_ge (hmin _ (mem_filter.mpr
    ⟨mem_univ _,fun y hy => hv y (mem_of_mem_erase hy),e⟩))

def palette (j : Fin m) := (chosen j).choose

theorem palette_cover (j : Fin m) : Covers (palette j) := (chosen j).choose_spec.2.1

theorem palette_private {j : Fin m} {x : Coarse j} (hx : x ∈ palette j) :
    ∃ c : Color m, ∀ y ∈ palette j, ∀ d, y + tip j d = x + tip j c → y = x ∧ d = c := by
  have hn := (chosen j).choose_spec.2.2 x hx
  change ¬ Covers ((palette j).erase x) at hn
  unfold Covers at hn
  push Not at hn
  obtain ⟨r,hr⟩ := hn
  obtain ⟨y,hy,c,e⟩ := palette_cover j r
  have unique (z : Coarse j) (hz : z ∈ palette j) (d : Color m) (he : z + tip j d = r) :
      z = x := by
    by_contra h
    exact hr _ (mem_erase.mpr ⟨h,hz⟩) d he
  have yx := unique y hy c e
  subst y
  refine ⟨c,fun z hz d he => ?_⟩
  have zx := unique z hz d (he.trans e)
  subst z
  exact ⟨rfl,tip_inj j (add_left_cancel he)⟩

theorem rho_private {j : Fin m} {x : Coarse j} (hx : x ∈ palette j)
    {c d : Color m} (e : x + tip j c = rho j + tip j d) : x = rho j ∧ c = d := by
  have er := ((chosen j).choose_spec.1 _ hx).resolve_right (fun h => h.2 c d e)
  subst x
  exact ⟨rfl,tip_inj j (add_left_cancel e)⟩

theorem rho_mem (j : Fin m) : rho j ∈ palette j := by
  obtain ⟨x,hx,c,e⟩ := palette_cover j (rho j + tip j 0)
  exact (rho_private hx e).1 ▸ hx


theorem sum_tip (j : Fin m) {ι : Type} (s : Finset ι) (c : ι → Color m) (i : Color m) :
    (∑ t ∈ s, tip j (c t)) i = (#(s.filter (fun t => i = c t)) : ZMod (prime (j,.inl i))) := by
  rw [Finset.sum_apply]
  simp [tip]

/-- Thus an arm coordinate cannot be supplied by a short list
of special terms unless it is supplied by exactly m identical tips. -/
theorem palette_short {j : Fin m} {ι : Type} {s : Finset ι} {c : ι → Color m}
    (h : #s ≤ m+1) (hs : (∑ t ∈ s, tip j (c t)) ∈ palette j) :
    (∑ t ∈ s, tip j (c t)) = rho j ∧ #(s.filter (fun t => 0 = c t)) = m := by
  have av := (chosen j).choose_spec.1 _ hs
  have hr : (∑ t ∈ s, tip j (c t)) = rho j := by
    apply av.resolve_right
    rintro ⟨(⟨i,hi⟩ | ⟨i,hi⟩),_⟩
    · rw [sum_tip] at hi
      exact read_ne_neg ((card_filter_le _ _).trans h) hi
    · have ht : #(insert i (s.image c)) < #(univ : Finset (Color m)) := by
        rw [card_univ,Fintype.card_fin]
        have := card_insert_le i (s.image c)
        have h' : #(s.image c) ≤ #s := card_image_le
        omega
      obtain ⟨t,_,ht⟩ := exists_mem_notMem_of_card_lt_card ht
      rw [mem_insert,not_or] at ht
      apply hi t ht.1
      rw [Finset.sum_apply]
      exact sum_eq_zero fun k hk => tip_off _ (fun e => ht.2 (mem_image.mpr ⟨k,hk,e.symm⟩))
  refine ⟨hr,?_⟩
  have he := congrFun hr 0
  rw [sum_tip,rho_zero] at he
  exact read_eq ((card_filter_le _ _).trans (by omega)) (by omega) he

theorem palette_ne_zero {j : Fin m} {s : Coarse j} (hs : s ∈ palette j) : s ≠ 0 := by
  rintro rfl
  have a := palette_short (s := (∅ : Finset Unit)) (j := j) (c := fun _ => 0)
    (by simp) (by simpa using hs)
  have := j.isLt
  simp at a
  omega

theorem rho_add_notMem (j : Fin m) (c : Color m) : rho j + tip j c ∉ palette j := by
  intro e
  have hh := (chosen j).choose_spec.1 _ e
  have ne : rho j + tip j c ≠ rho j := by
    intro u
    have v : tip j c = 0 := add_left_cancel (u.trans (add_zero _).symm)
    have t := congrFun v c
    rw [tip_self,Pi.zero_apply] at t
    have : (1:ℕ) = 0 := read_eq (i := (j,.inl c)) (by omega) (by omega)
      (by rw [Nat.cast_one,Nat.cast_zero]; exact t)
    omega
  obtain ⟨⟨i,hi⟩ | ⟨i,hi⟩,_⟩ := hh.resolve_left ne
  · exact rho_add_ne_neg j i c hi
  · have h : #{(0 : Color m),c,i} < #(univ : Finset (Color m)) := by
      rw [card_univ,Fintype.card_fin]
      have a := card_insert_le (0 : Color m) {c,i}
      have t := card_insert_le c {i}
      rw [card_singleton] at t
      omega
    obtain ⟨t,_,ht⟩ := exists_mem_notMem_of_card_lt_card h
    simp only [mem_insert,mem_singleton,not_or] at ht
    exact hi t ht.2.2 (by rw [Pi.add_apply,rho_off j ht.1,tip_off j ht.2.1,add_zero])

end
end RichBasis.Powers
