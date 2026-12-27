import RichBasis.Slots

/-!
# Overlapping bands below the target

In band `j` we use `j` high slots and `k-j` low slots, followed by two
low summands. Each slot has a small deficit relative to its reference
point. The two final summands absorb the deficits and the division remainder.
-/

namespace RichBasis.Block

open Finset

variable {k : ℕ} (b : Block k) {A : Set ℕ}

private theorem reference_sum (S : Finset (Fin k)) (H t : ℕ) :
    (∑ i : Fin k, if i ∈ S then H else t) = S.card * H + (k-S.card) * t := by
  have h := card_filter_add_card_filter_not (s := univ) (fun i : Fin k => i ∈ S)
  simp only [filter_mem_eq_inter, univ_inter, card_univ, Fintype.card_fin] at h
  rw [sum_ite (fun _ => H) (fun _ => t)]
  simp only [filter_mem_eq_inter, univ_inter, sum_const, Nat.nsmul_eq_mul]
  rw [show #{i : Fin k | i ∉ S} = k-S.card by omega]

private theorem room {P W U T : ℕ} (k : ℕ) (hp : P < U)
    (hw : W ≤ (k+2)*(12*U)) (hu : C k * U ≤ T) :
    (k+2)*(P+W+1) ≤ T ∧ (k+2)*(k*W+k+2) ≤ T := by
  have hu' : 1 ≤ U := by omega
  have h1 : P+W+1 ≤ U + (k+2)*(12*U) := by omega
  have h2 : k*W+k+2 ≤ k*((k+2)*(12*U))+(k+2)*U := by
    have := Nat.mul_le_mul_left k hw
    have := Nat.le_mul_of_pos_right (k+2) hu'
    omega
  constructor
  · refine (Nat.mul_le_mul_left _ h1).trans (le_trans ?_ hu)
    unfold C
    ring_nf
    omega
  · refine (Nat.mul_le_mul_left _ h2).trans (le_trans ?_ hu)
    unfold C
    ring_nf
    omega

private theorem get_center {j n H L T P W : ℕ} (hj : j ≤ k)
    (h₁ : j*H + T ≤ n) (h₂ : n + T ≤ j*H + (k-j+2)*L)
    (hp : (k+2)*(P+W+1) ≤ T) (hw : (k+2)*(k*W+k+2) ≤ T) :
    ∃ t, P+W < t ∧ t + (k*W + k + 2) ≤ L ∧
      j*H + (k-j)*t + 2*t ≤ n ∧ n ≤ j*H + (k-j)*t + 2*t + (k+2) := by
  let d := k-j+2
  have hd : 0 < d := by unfold d; omega
  have hdk : d ≤ k+2 := by unfold d; omega
  let t := (n-j*H) / d
  have ht : d*t ≤ n-j*H := Nat.mul_div_le _ _
  have hr := Nat.mod_lt (n-j*H) hd
  have he : (n-j*H) % d + d*t = n-j*H := Nat.mod_add_div _ _
  refine ⟨t, ?_, ?_, ?_⟩
  · have h' := (Nat.mul_le_mul_right (P+W+1) hdk).trans hp
    have he' : P+W+1 ≤ t := by
      apply (Nat.le_div_iff_mul_le hd).mpr
      rw [mul_comm]
      omega
    omega
  · apply Nat.le_of_mul_le_mul_left _ hd
    rw [Nat.mul_add]
    have h' := (Nat.mul_le_mul_right (k*W+k+2) hdk).trans hw
    have e : d*L = (k-j+2)*L := rfl
    omega
  · have hdt : d*t = (k-j)*t + 2*t := Nat.add_mul _ _ _
    omega

private theorem deficits {S : Finset (Fin k)} {W t n H : ℕ} {x : Fin k → ℕ}
    (hx : ∀ i, x i + 10 ≤ (if i ∈ S then H else t) ∧
      (if i ∈ S then H else t) ≤ x i + W)
    (h₁ : S.card*H + (k-S.card)*t + 2*t ≤ n)
    (h₂ : n ≤ S.card*H + (k-S.card)*t + 2*t + (k+2))
    (hk : 1 ≤ k) :
    ∃ z, 10 ≤ z ∧ z ≤ k*W+k+2 ∧ (∑ i, x i) + 2*t + z = n := by
  have h := sum_le_sum (s := univ) (fun i _ => (hx i).1)
  have g := sum_le_sum (s := univ) (fun i _ => (hx i).2)
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, reference_sum] at h
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, reference_sum] at g
  exact ⟨n - ((∑ i, x i) + 2*t), by omega, by omega, by omega⟩

theorem band (fit : b.Fits A) {n j T W q U : ℕ}
    (hj : j ≤ k) (h₁ : j*b.H + T ≤ n) (h₂ : n + T ≤ j*b.H + (k-j+2)*b.L)
    (hp : b.P < U) (hu : C k * U ≤ T)
    (hw : (k+2)*(12*q) ≤ W) (hw' : W ≤ (k+2)*(12*U))
    (hi : 0 < j → (k+2)*(b.M*q) ≤ W ∧ W ≤ b.D) :
    Many A k n b.s q := by
  obtain ⟨hp',hw''⟩ := room k hp hw' hu
  obtain ⟨t,ht,ht',hn,hn'⟩ := get_center hj h₁ h₂ hp' hw''
  obtain ⟨S,_,he⟩ := exists_subset_card_eq (s := (univ : Finset (Fin k)))
    (n := j) (by simpa)
  subst j
  obtain ⟨x,hx,hinj,hsep,hdef⟩ := b.slots fit S hw ht (by omega)
    (fun h => hi (card_pos.mpr h))
  apply Many.of_slots x hx hinj
  intro f
  obtain ⟨z,hz,hz',he⟩ := deficits (x := fun i => x i (f i))
    (fun i => hdef i (f i)) hn hn' b.hk
  obtain ⟨a,c,ha,hac,hc,ga,gc,hs⟩ := b.pair t z hz
  have := b.sp
  refine ⟨a,c,⟨fit.low (by omega) (by omega) ga, by omega⟩,
    ⟨fit.low (by omega) (by omega) gc, by omega⟩, hac.ne, ?_, ?_⟩
  · intro i j; have := hsep i j; omega
  · omega

theorem small (fit : b.Fits A) {n : ℕ} (hn : C k * (b.P+1) ≤ n)
    (hd : n ≤ b.D) : Many A k n b.s (n / C k) := by
  have hp := C_ge k
  have ht : b.P+1 ≤ n / C k := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < C k)).mpr
    rwa [mul_comm]
  apply b.band fit (j := 0) (T := n) (U := n / C k) (W := (k+2)*(12*(n / C k)))
    (by omega) (by simp) _ ht (Nat.mul_div_le _ _) le_rfl le_rfl (by omega)
  have := b.dl
  have := Nat.le_mul_of_pos_left b.L (show 0 < k+2 by omega)
  simp only [zero_mul, zero_add, Nat.sub_zero]
  omega

theorem middle (fit : b.Fits A) {n : ℕ} (hn : b.D ≤ n)
    (hmax : n + b.D ≤ k*b.H + 2*b.L) : Many A k n b.s b.Q := by
  let p (j : ℕ) := j*b.H + b.D ≤ n
  let j := Nat.findGreatest p k
  have hj : j ≤ k := Nat.findGreatest_le _
  have h₁ : j*b.H + b.D ≤ n := Nat.findGreatest_spec (P := p) (Nat.zero_le k)
    (by simpa [p])
  have h₂ : n + b.D ≤ j*b.H + (k-j+2)*b.L := by
    by_cases e : j = k
    · simpa [e] using hmax
    · have hlt : ¬ p (j+1) := Nat.findGreatest_is_greatest
        (show j < j+1 by omega) (by omega : j+1 ≤ k)
      unfold p at hlt
      rw [Nat.add_mul] at hlt
      have := Nat.mul_le_mul_right b.L (show 3 ≤ k-j+2 by omega)
      have := b.overlap
      omega
  have hpm := b.pm; have := b.mq
  have hm : 12 ≤ b.M := by have := b.hs; have := b.sp; omega
  apply b.band fit (U := b.M*b.Q) (W := b.J) hj h₁ h₂ (by omega) b.hd.ge
  · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hm)
  · exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by decide))
  · exact fun _ => ⟨le_rfl,b.jd⟩

end RichBasis.Block
