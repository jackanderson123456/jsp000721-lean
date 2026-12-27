import Mathlib.Data.Nat.Choose.Bounds
import RichBasis.Rising.Schedule

/-!
# How many different tests have a specified latest age?
-/

namespace RichBasis.Rising

open Finset Filter Powers
open Wide hiding World Layout Plan Block
open Wide.Size
open scoped Classical
noncomputable section
variable {m : ℕ}

namespace Design
variable (P : Design m)

variable {j t : ℕ}

theorem add_power {u v a b d : ℕ} (p : 2 ≤ t) (x : u ≤ t^a) (y : v ≤ t^b)
    (ha : a < d) (hb : b < d) : u+v ≤ t^d := by
  have k : 0 < t := by omega
  have r := x.trans (Nat.pow_le_pow_right k (show a ≤ d-1 by omega))
  have s := y.trans (Nat.pow_le_pow_right k (show b ≤ d-1 by omega))
  have e : t^(d-1) * t = t^d := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  exact (show u+v ≤ t^(d-1) * 2 by omega).trans
    ((Nat.mul_le_mul_left _ p).trans_eq e)

theorem mul_power {u v a b : ℕ} (x : u ≤ t^a) (y : v ≤ t^b) :
    u*v ≤ t^(a+b) := by rw [pow_add]; exact Nat.mul_le_mul x y

theorem age_power (p : 5 ≤ t) (h : j ≤ t+1) : j+1 ≤ t^2 := by nlinarith

theorem cap_power (p : 5 ≤ t) (b : 2*(m+1)+2 ≤ t) (h : j ≤ t+1) :
    cap m j ≤ t^4 := by
  have l : (j+2)^2 ≤ (2*t)^2 := Nat.pow_le_pow_left (by omega) _
  have r : 5*t^2 ≤ t^3 := by
    rw [pow_succ, mul_comm 5]
    exact Nat.mul_le_mul_left _ p
  have a : cap m j ≤ t^3 := by unfold cap; nlinarith
  exact a.trans (Nat.pow_le_pow_right (by omega) (by decide))

def routes (j : ℕ) : Finset P.Route :=
  let I := range (j+1)
  let V := range (cap m j)
  let D : Finset P.Line := I ×ˢ (univ ×ˢ I)
  let C : Finset P.Cell := D ×ˢ V
  let T : Finset Tip := I ×ˢ V
  D.disjSum (I.disjSum (T ×ˢ C))

theorem routes_bound (p : 5 ≤ t) (b : 2*(m+1)+2 ≤ t)
    (s : Fintype.card P.Stem ≤ t) (h : j ≤ t+1) :
    #(P.routes j) ≤ t^17 := by
  have a := age_power p h
  have c := cap_power p b h
  have y : Fintype.card P.Stem ≤ t^1 := by rwa [pow_one]
  have d := mul_power a (mul_power y a)
  have e := mul_power (mul_power a c) (mul_power d c)
  have f : 2 ≤ t := by omega
  simp only [routes,card_disjSum,card_product,card_univ,card_range]
  exact add_power f d (add_power (d := 16) f a e (by decide) (by decide))
    (by decide) (by decide)

def shortLists (m j : ℕ) : Finset (Finset ℕ) :=
  powersetCard j (range (cap m j)) ∪ powersetCard (j+1) (range (cap m j))

theorem jobs_sub (j : ℕ) : P.jobs j ⊆ P.routes j ×ˢ shortLists m j := by
  intro a h
  obtain ⟨ok,g⟩ := P.jobs_iff.mp h
  have mem : a ∈ P.routes j ×ˢ (range (cap m j)).powerset := (mem_filter.mp h).1
  obtain ⟨r,q⟩ := mem_product.mp mem
  refine mem_product.mpr ⟨r,mem_union.mpr ?_⟩
  have l := (mem_powerset.mp q)
  have b := ok.2.2
  have u := P.source_le a.1
  rcases eq_or_ne (#a.2) j with k|k
  · exact .inl (mem_powersetCard.mpr ⟨l,k⟩)
  · exact .inr (mem_powersetCard.mpr ⟨l,by omega⟩)

theorem short_bound (p : 5 ≤ t) (b : 2*(m+1)+2 ≤ t) (h : j ≤ t+1) :
    #(shortLists m j) ≤ t^(4*(j+1)+1) := by
  have f (k : ℕ) : #(powersetCard k (range (cap m j))) ≤ t^(4*k) := by
    rw [card_powersetCard,card_range,pow_mul]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (cap_power p b h) _)
  exact (card_union_le _ _).trans (add_power (by omega) (f j) (f (j+1)) (by omega) (by omega))

theorem count_bound (p : 5 ≤ t) (b : 2*(m+1)+2 ≤ t)
    (s : Fintype.card P.Stem ≤ t) (h : j ≤ t+1) :
    P.count j ≤ t^(30*t) := by
  rw [count,Fintype.card_coe]
  apply (card_le_card (P.jobs_sub j)).trans
  rw [card_product]
  exact (mul_power (P.routes_bound p b s h) (short_bound p b h)).trans
    (Nat.pow_le_pow_right (by omega) (by omega))

theorem delay_bound {i : ℕ} {a : P.Task} (e : P.run i = some a)
    (p : 5 ≤ t) (b : 2*(m+1)+2 ≤ t) (s : Fintype.card P.Stem ≤ t)
    (h : P.source a.1 ≤ t) :
    i+3 ≤ t^(100*t) := by
  have d : P.latest a.1 ≤ t+1 := by have := P.source_le a.1; omega
  obtain ⟨_,_,v,bv,rfl⟩ := P.run_info e
  have x : v ≤ t^(30*t) := bv.le.trans (P.count_bound p b s d)
  have y : P.latest a.1 ≤ t^(30*t) := (Nat.le_succ _).trans
    ((age_power p d).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have c : 2 ≤ t := by omega
  have lo : max (P.latest a.1) v + 1 ≤ t^(30*t+1) :=
    add_power c (max_le y x) (show 1 ≤ t^0 by simp) (by omega) (by omega)
  have q := (Nat.pair_lt_max_add_one_sq (P.latest a.1) v).le.trans
    (Nat.pow_le_pow_left lo 2)
  rw [← pow_mul] at q
  rw [Nat.add_assoc]
  exact add_power c q (show 2+3 ≤ t^1 by rwa [pow_one]) (by omega) (by omega)

end Design

end
end RichBasis.Rising
