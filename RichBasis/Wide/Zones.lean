import RichBasis.Wide.Set

/-!
# Reading the scales of a packet

Index 0 is the pivot. When a sum is in the current window,
earlier packet entries are negligible and later ones impossible.
Only the number of current entries and the position of the pivot
are needed to read the coarse location of the sum.
-/

namespace RichBasis.Wide

open Finset Filter Powers
noncomputable section
variable {m : ℕ}

open Size
open scoped Classical

namespace World
variable (w : World m)

variable {i x y : ℕ} {u : Key m} {l : Fin (m+1)}

theorem bias_bound (i : ℕ) (u : Key m) : w.bias i u ≤ w.s.G i := by
  unfold bias; split <;> omega

theorem zone_value (h : w.ZoneAt i u l x) :
    3*w.s.U i ≤ x ∧ x ≤ 2*w.s.N i := by
  have gb := w.bias_bound i u
  have a := Nat.mul_le_mul_left m gb
  have := w.s.deq i
  have := w.s.gd i
  have := w.s.dn i
  have := w.s.ug i
  have := w.s.vu i
  unfold ZoneAt at h
  split at h <;> omega

theorem zone_window (h : w.Zone (u,l) x)
    (hi : x ≤ w.s.U (i+1) + period m) : w.ZoneAt i u l x ∨ x ≤ w.s.V i := by
  obtain ⟨j,hj⟩ := h
  have a := w.zone_value hj
  rcases lt_trichotomy j i with p|rfl|p
  · have := w.s.earlier p
    exact .inr (by omega)
  · exact .inl hj
  · have hh : w.s.U (i+1) ≤ w.s.U j := w.s.umono.monotone p
    have := w.s.vu (i+1)
    have := w.s.large (i+1)
    omega

def rest (m : ℕ) := univ.erase (0 : Fin (m+1))

@[simp] theorem rest_size (m : ℕ) : #(rest m) = m := by simp [rest]

theorem rest_sum {α : Type} [AddCommMonoid α] (f : Fin (m+1) → α) :
    (∑ l ∈ rest m, f l) + f 0 = ∑ l, f l := sum_erase_add _ _ (mem_univ _)

theorem count_rest (f : Fin (m+1) → ℕ)
    (h : ∀ l, w.ZoneAt i u l (f l) ∨ f l ≤ w.s.V i) :
    ∃ k ≤ m, k*(w.s.D i+w.bias i u) ≤ ∑ l ∈ rest m, f l ∧
      (∑ l ∈ rest m, f l) ≤ k*(w.s.D i+w.bias i u) + m*w.s.V i ∧
      (k = m → ∀ l ∈ rest m, w.ZoneAt i u l (f l)) := by
  let C := (rest m).filter fun l => w.ZoneAt i u l (f l)
  let a := fun l => if w.ZoneAt i u l (f l) then w.s.D i+w.bias i u else 0
  have bounds (l) (hl : l ∈ rest m) : a l ≤ f l ∧ f l ≤ a l + w.s.V i := by
    have ne := (mem_erase.mp hl).1
    unfold a
    split
    · rename_i e
      rw [ZoneAt,if_neg ne] at e
      exact ⟨e.1,e.2.1⟩
    · rename_i n
      exact ⟨Nat.zero_le _,by rw [zero_add]; exact (h l).resolve_left n⟩
  have sub : C ⊆ rest m := filter_subset _ _
  have e : ∑ l ∈ rest m, a l = #C*(w.s.D i+w.bias i u) := by
    unfold a C
    rw [← sum_filter,sum_const,smul_eq_mul]
  have b := sum_le_sum fun l hl => (bounds l hl).1
  have t := sum_le_sum fun l hl => (bounds l hl).2
  rw [e] at b
  rw [sum_add_distrib,e,sum_const,smul_eq_mul,rest_size] at t
  refine ⟨#C,(card_le_card sub).trans (rest_size m).le,b,t,?_⟩
  intro he l hl
  have eq := eq_of_subset_of_card_le sub (by rw [rest_size,he])
  exact (mem_filter.mp (show l ∈ C by rwa [eq])).2

/-- The second entry is either zero or h, according as the pivot
comes from the past or from the current stage. -/
def Spot (i y b c p : ℕ) : Prop :=
  0 < c ∧ c ≤ m+1 ∧ (p = 0 ∨ p = m+1) ∧
  c*w.s.D i+c*b ≤ y+p*b+115*w.s.U i ∧
  y+p*b ≤ c*w.s.D i+c*b+16*w.s.U i

theorem spot (f : Fin (m+1) → ℕ)
    (h : ∀ l, w.Zone (u,l) (f l)) (e : ∑ l, f l = y + anchor u)
    (lo : w.s.U i ≤ 2*y) (hi : y ≤ w.s.U (i+1)) :
    ∃ c p, w.Spot i y (w.bias i u) c p ∧
      (c = m+1 → ∀ l, w.ZoneAt i u l (f l)) := by
  have a := anchor_spec u
  have r (l) : w.ZoneAt i u l (f l) ∨ f l ≤ w.s.V i := by
    have t : f l ≤ ∑ j, f j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ l)
    exact w.zone_window (h l) (by omega)
  obtain ⟨k,km,x,z,q⟩ := w.count_rest f r
  rw [Nat.mul_add] at x z
  have eq := (rest_sum f).trans e
  have := w.s.ueq i
  have := w.s.large i
  rcases r 0 with pivot|small
  · refine ⟨k+1,m+1,?_,?_⟩
    · rw [ZoneAt,if_pos rfl] at pivot
      refine ⟨by omega,by omega,.inr rfl,?_⟩
      simp only [Nat.add_mul,one_mul]
      constructor <;> omega
    · intro num l
      by_cases ne : l = 0
      · rwa [ne]
      exact q (by omega) l (mem_erase.mpr ⟨ne,mem_univ l⟩)
  · refine ⟨k,0,?_,fun a' => (by omega : False).elim⟩
    have non : 0 < k := by
      by_contra! e'
      rw [show k = 0 by omega,zero_mul,zero_mul] at z
      omega
    unfold Spot
    rw [zero_mul]
    omega

end World

end
end RichBasis.Wide
