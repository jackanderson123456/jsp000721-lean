import RichBasis.Threshold.Tuples

/-!
# A non-vacuous family of examples with the correct least order

With h=m+1, take two residue classes 0 and 1 modulo m+2 and omit
the first member of each. The class m+1 needs at least m+1 terms.
There are nevertheless order n^m distinct-term representations.
-/

namespace RichBasis.Threshold

open Finset ComplexConjugate
noncomputable section

open scoped Classical
open Filter

namespace Example

variable {m q n : ℕ}

def base (m : ℕ) := {x : ℕ | ∃ b ≤ 1, ∃ v > 0, x = b+(m+2)*v}

theorem positive (m : ℕ) : 0 ∉ base m := by
  rintro ⟨b,_,v,hv,e⟩
  have : 0 < (m+2)*v := by positivity
  omega

private theorem sum_residue (T : Multiset ℕ) (mbr : ∀ u ∈ T, u ∈ base m) :
    ∃ k ≤ T.card, ∃ t, T.sum = k+(m+2)*t := by
  induction T using Multiset.induction_on with
  | empty => exact ⟨0,by simp,0,by simp⟩
  | @cons a T ih =>
    obtain ⟨b,hb,v,_,e⟩ := mbr a (Multiset.mem_cons_self _ _)
    obtain ⟨k,hk,t,r⟩ := ih fun _ m => mbr _ (Multiset.mem_cons_of_mem m)
    refine ⟨b+k,by rw [Multiset.card_cons]; omega,v+t,?_⟩
    rw [Multiset.sum_cons,e,r]
    ring

theorem lower_order (m : ℕ) : ¬ Basis (base m) m := by
  intro h
  obtain ⟨N,f⟩ := eventually_atTop.mp h
  have large := Nat.le_mul_of_pos_left N (by omega : 0 < m+2)
  obtain ⟨T,mbr,c,s⟩ := f (m+1+(m+2)*N) (by omega)
  obtain ⟨k,hk,t,e⟩ := sum_residue T mbr
  rcases le_or_gt t N with l|l
  · have := Nat.mul_le_mul_left (m+2) l
    omega
  · have := Nat.mul_le_mul_left (m+2) (show N+1 ≤ t from l)
    rw [Nat.mul_add,mul_one] at this
    omega

private theorem bits (e : ℕ) (he : e < m+2) :
    ∃ b : Fin m → ℕ, (∀ i, b i ≤ 1) ∧ ∃ r ≤ 1, (∑ i, b i) + r = e := by
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq
    (show min e m ≤ (univ : Finset (Fin m)).card by simp)
  let b (i : Fin m) := if i ∈ s then 1 else 0
  refine ⟨b,by intro i; unfold b; split <;> omega,e-min e m,by omega,?_⟩
  have sum : ∑ i, b i = s.card := by
    unfold b
    rw [← sum_filter]
    simp
  rw [sum,hs]
  omega

def slot (i : Fin m) (j : Fin q) := i.val*q+j.val+1

theorem slot_le (i : Fin m) (j : Fin q) : slot i j ≤ m*q := by
  have l := Nat.mul_le_mul_right q (show i.val+1 ≤ m from i.isLt)
  rw [Nat.add_mul,one_mul] at l
  unfold slot
  omega

theorem slot_inj {i u : Fin m} {j v : Fin q} (e : slot i j = slot u v) : i = u ∧ j = v := by
  have less {i u : Fin m} {j v : Fin q} (l : i < u) : slot i j < slot u v := by
    have b := Nat.mul_le_mul_right q (show i.val+1 ≤ u.val from l)
    rw [Nat.add_mul,one_mul] at b
    unfold slot
    omega
  rcases lt_trichotomy i u with l|rfl|l
  · exact ((less l).ne e).elim
  · unfold slot at e
    exact ⟨rfl,Fin.ext (by omega)⟩
  · exact ((less l).ne e.symm).elim

theorem same_block {b r x y : ℕ} (hb : b ≤ 1) (hr : r ≤ 1)
    (e : b+(m+2)*x = r+(m+2)*y) : x = y := by
  have lt {u v : ℕ} (l : u < v) : 1+(m+2)*u < (m+2)*v := by
    have a := Nat.mul_le_mul_left (m+2) (show u+1 ≤ v from l)
    rw [Nat.mul_add,mul_one] at a
    omega
  rcases lt_trichotomy x y with l|l|l
  · have := lt l; omega
  · exact l
  · have := lt l; omega

theorem blocks (large : 1 ≤ q) (hn : (m+2)^3*q ≤ n) :
    q^m ≤ (reps (base m) (m+1) n).card := by
  have low : m*(m*q)+m*q < n/(m+2) := by
    have below : (m+2)^2*q ≤ n/(m+2) := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < m+2)]
      convert hn using 1
      ring
    apply lt_of_lt_of_le _ below
    nlinarith [Nat.zero_le (m*q)]
  obtain ⟨b,hb,r,hr,he⟩ := bits (n%(m+2)) (Nat.mod_lt _ (by omega))
  let s (f : Fin m → Fin q) := ∑ i, slot i (f i)
  have s_le (f) : s f ≤ m*(m*q) := by
    have u := sum_le_card_nsmul univ (fun i => slot i (f i)) (m*q) (fun i _ => slot_le i _)
    rwa [card_univ,Fintype.card_fin,smul_eq_mul] at u
  let v (f) := n/(m+2)-s f
  have v_gt (f) : m*q < v f := by unfold v; have := s_le f; omega
  let x (i : Fin m) (j : Fin q) := b i + (m+2)*slot i j
  let y (f) := r + (m+2)*v f
  have uniq (i j u l) (e : x i j = x u l) : i = u ∧ j = l :=
    slot_inj (same_block (hb i) (hb u) e)
  have diff (i j f) : x i j ≠ y f := by
    intro e
    exact (slot_le i j).not_gt ((same_block (hb i) hr e).symm ▸ v_gt f)
  let F (f : Fin m → Fin q) := insert (y f) (univ.image fun i => x i (f i))
  have good (f) : F f ∈ reps (base m) (m+1) n := by
    have inj : Function.Injective (fun i => x i (f i)) := fun _ _ e => (uniq _ _ _ _ e).1
    have fresh : y f ∉ univ.image (fun i => x i (f i)) := by
      intro hu
      obtain ⟨i,_,e⟩ := mem_image.mp hu
      exact diff _ _ _ e
    unfold F
    apply mem_reps.mpr
    refine ⟨?_,?_,?_⟩
    · rw [card_insert_of_notMem fresh,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
    · intro t ht
      simp only [mem_insert,mem_image] at ht
      rcases ht with rfl|⟨i,_,rfl⟩
      · exact ⟨r,hr,v f,(Nat.zero_le _).trans_lt (v_gt f),rfl⟩
      · exact ⟨b i,hb i,slot i (f i),Nat.succ_pos _,rfl⟩
    · rw [sum_insert fresh,sum_image inj.injOn]
      unfold x y
      rw [sum_add_distrib,← mul_sum]
      have vs : v f + s f = n/(m+2) := Nat.sub_add_cancel ((s_le f).trans (by omega))
      calc
        _ = ((∑ i, b i)+r)+(m+2)*(v f+s f) := by unfold s; ring
        _ = n := by rw [he,vs,Nat.mod_add_div]
  have inj : Function.Injective F := by
    intro f g e
    funext i
    have m : x i (f i) ∈ F g := by
      rw [← e]
      exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))
    simp only [F,mem_insert,mem_image] at m
    rcases m with u|⟨j,_,u⟩
    · exact (diff _ _ _ u).elim
    · obtain ⟨rfl,d⟩ := uniq _ _ _ _ u
      exact d.symm
  have count : (univ : Finset (Fin m → Fin q)).card ≤ (reps (base m) (m+1) n).card :=
    card_le_card_of_injOn F (fun f _ => good f) inj.injOn
  simpa [Fintype.card_fun] using count

def den (m : ℕ) := 2*(m+2)^3

theorem abundant (h : (m+2)^3 ≤ n) : n^m ≤ (den m)^m * (reps (base m) (m+1) n).card := by
  let d := (m+2)^3
  let q := n/d
  have dp : 0 < d := by unfold d; positivity
  have pq : 1 ≤ q := Nat.le_div_iff_mul_le dp |>.mpr (by rw [one_mul]; exact h)
  have b := blocks (m := m) (n := n) pq (Nat.mul_div_le n d)
  have hn : n ≤ den m * q := by
    have ex : n < (q+1)*d := (Nat.div_lt_iff_lt_mul dp).mp (Nat.lt_succ_self q)
    have k := Nat.mul_le_mul_right d (show q+1 ≤ 2*q by omega)
    exact ex.le.trans (k.trans (by change 2*q*d ≤ 2*d*q; exact le_of_eq (by ring)))
  refine (Nat.pow_le_pow_left hn m).trans ?_
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ b

theorem distinct (m : ℕ) : Distinct (base m) (m+1) := by
  apply eventually_atTop.mpr
  refine ⟨(m+2)^3,fun n hn => card_pos.mp ?_⟩
  have pos : 0 < n := lt_of_lt_of_le (by positivity) hn
  have p : 0 < (den m)^m * (reps (base m) (m+1) n).card :=
    (pow_pos pos _).trans_le (abundant hn)
  exact Nat.pos_of_mul_pos_left p

theorem rich (hm : 1 ≤ m) {ε c : ℝ} (he : ε < 1) (_hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      c*(n:ℝ)^(((m-1:ℕ):ℝ)+ε) ≤ ((reps (base m) (m+1) n).card:ℝ) := by
  have high : Tendsto (fun n : ℕ => (n:ℝ)^(1-ε)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 1-ε)).comp tendsto_natCast_atTop_atTop
  apply ((tendsto_atTop.mp high ((den m:ℝ)^m*c)).and
    (eventually_ge_atTop ((m+2)^3))).mono
  rintro n ⟨b,hn⟩
  have dp : 0 < den m := by unfold den; positivity
  have pn : 0 < n := lt_of_lt_of_le (by positivity) hn
  have np : (0:ℝ) < n := by exact_mod_cast pn
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (den m:ℝ)^m)
  calc
    _ = (den m:ℝ)^m*c*((n:ℝ)^(((m-1:ℕ):ℝ)+ε)) := by ring
    _ ≤ (n:ℝ)^(1-ε)*(n:ℝ)^(((m-1:ℕ):ℝ)+ε) :=
      mul_le_mul_of_nonneg_right b (by positivity)
    _ = (n:ℝ)^m := by
      rw [← Real.rpow_add np,Nat.cast_sub hm,Nat.cast_one,
        show 1-ε+((m:ℝ)-1+ε) = m by ring,Real.rpow_natCast]
    _ ≤ _ := by exact_mod_cast abundant hn

end Example

/-- The sufficient condition can be met even with least order h and
when the count is restricted to exactly h distinct terms. -/
theorem attainable {h : ℕ} (hh : 2 ≤ h) :
    ∃ A : Set ℕ, 0 ∉ A ∧ ¬ Basis A (h-1) ∧ Distinct A h ∧
      ∀ ε : ℝ, ε < 1 → ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop,
        c*(n:ℝ)^(((h-2:ℕ):ℝ)+ε) ≤ ((reps A h n).card:ℝ) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  exact ⟨Example.base m,Example.positive m,Example.lower_order m,Example.distinct m,
    fun _ he _ hc => Example.rich (m := m) (by omega) he hc⟩


end
end RichBasis.Threshold
