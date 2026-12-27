import RichBasis.Rising.Usable
import RichBasis.Wide.Progression

/-!
# A transversal for every representation of a scheduled target
-/

namespace RichBasis.Rising

open Finset Filter Powers
open Wide hiding World Layout Plan Block
open Wide.Size
open scoped Classical
noncomputable section
variable {m : ℕ}

open Design

namespace Site
variable (w : Site m)
variable {i j k v : ℕ}

open Threshold
variable {a : w.P.Task}

def chosenSet (a : w.P.Task) := a.2.image (w.row a.1)

theorem card_chosen (ok : w.P.allowed a) :
    #(w.chosenSet a) = w.P.source a.1 + 1 :=
  (card_image_iff.mpr (w.row_inj ok)).trans ok.2.2

theorem pos_chosen (e : w.P.run i = some a) {x : ℕ} (g : x ∈ w.chosenSet a) :
    0 < x := by
  obtain ⟨v,h,rfl⟩ := mem_image.mp g
  exact (w.row_available e h).1

theorem transversal (e : w.P.run i = some a)
    {T : Multiset ℕ} (t : T ∈ allReps w.world.A (m+1) (w.world.target i)) :
    T.card = m+1 ∧ ∃ x ∈ w.chosenSet a, x ∈ T := by
  obtain ⟨b,k,s⟩ := mem_allReps.mp t
  obtain ⟨f,r⟩ := exists_bag _ (pad_size k)
  let B := {x | x ∈ bag f}
  have sub : B ⊆ insert 0 w.world.A := by
    intro x hx
    have h : x ∈ pad (m+1) T := r ▸ (show x ∈ bag f from hx)
    exact (pad_mem h).elim (fun p => .inr (b _ p)) Or.inl
  have hb : w.world.layout.In B := fun _ h => Layout.in_pad Set.Subset.rfl _ (sub h)
  have hf : Gives False B univ f (w.world.target i) :=
    ⟨fun i _ => bag_mem.mpr ⟨i,rfl⟩,by rw [← bag_sum,r,pad_sum,s],False.elim⟩
  obtain ⟨⟨x,hx,mem,l,y⟩,nz⟩ :=
    Layout.read_test w.P.hm (w.P.active_high i) (w.world.target_tag i) hb hf
  have full : T.card = m+1 := by
    by_contra ne
    have z : 0 ∈ bag f := by
      rw [r,pad]
      exact Multiset.mem_add.mpr (.inr (Multiset.mem_replicate.mpr ⟨by omega,rfl⟩))
    obtain ⟨i,hi⟩ := bag_mem.mp z
    exact nz i hi
  have phase := w.world.test_phase y (w.size _ _ mem l)
  obtain ⟨v,h,z⟩ := w.in_row e mem l phase
  refine ⟨full,x,mem_image.mpr ⟨v,h,z.symm⟩,?_⟩
  have g : x ∈ bag f := hx
  rw [r] at g
  refine (pad_mem g).resolve_right (fun t' => ?_)
  obtain ⟨i,hi⟩ := bag_mem.mp (show x ∈ bag f from hx)
  exact nz i (hi.trans t')

/-- The following two elementary bounds work for an arbitrary positive target
and any transversal made of positive integers, provided that short sums
do not occur. -/
theorem tuples (hm : 2 ≤ m) (A : Set ℕ) (n : ℕ) : (ordered A m n).card ≤ (n+1)^(m-1) := by
  let i : Fin m := ⟨0,by omega⟩
  let l : Fin m := ⟨1,by omega⟩
  have ne : i ≠ l := by intro e; have : (0:ℕ) = 1 := congrArg Fin.val e; omega
  have c := two_free (Q := n+1) (ordered_sum A m n) i l ne
    (fun x => x i) (fun _ hx => Nat.lt_succ_of_le ((ordered_sum _ _ _).bound hx _))
    (fun _ _ _ _ e _ => e)
  rw [show m-1 = m-2+1 by omega,pow_succ']
  exact c

theorem count_transversal (hm : 2 ≤ m) {A : Set ℕ} {n : ℕ} (hn : 0 < n)
    {S : Finset (Multiset ℕ)} (subS : S ⊆ allReps A (m+1) n)
    (U : Finset ℕ) (pos : ∀ x ∈ U, 0 < x)
    (all : ∀ T ∈ S, T.card = m+1 ∧ ∃ x ∈ U, x ∈ T) :
    #S ≤ #U * n^(m-1) := by
  let F := fun x => (ordered A m (n-x)).image (fun v => x ::ₘ bag v)
  have sub : S ⊆ U.biUnion F := by
    intro T t
    obtain ⟨k,x,hx,p⟩ := all T t
    obtain ⟨b,_,hs⟩ := mem_allReps.mp (subS t)
    obtain ⟨U,rfl⟩ := Multiset.exists_cons_of_mem p
    rw [Multiset.card_cons] at k
    rw [Multiset.sum_cons] at hs
    obtain ⟨f,rfl⟩ := exists_bag U (show U.card = m by omega)
    refine mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨f,mem_ordered.mpr ⟨?_,?_⟩,rfl⟩⟩
    · intro i
      exact b _ (Multiset.mem_cons.mpr (.inr (bag_mem.mpr ⟨i,rfl⟩)))
    · rw [← bag_sum]
      omega
  have c (x) (hx : x ∈ U) : #(F x) ≤ n^(m-1) := by
    have hp : 0 < x := pos x hx
    exact card_image_le.trans ((tuples hm A _).trans (Nat.pow_le_pow_left (by omega) _))
  have k := sum_le_sum c
  rw [sum_const,smul_eq_mul] at k
  exact (card_le_card sub).trans (card_biUnion_le.trans k)


theorem target_upper (e : w.P.run i = some a) :
    (allReps w.world.A (m+1) (w.world.target i)).card ≤
      (w.P.source a.1+1) * (w.world.target i)^(m-1) := by
  have t := count_transversal w.P.hm (Nat.zero_lt_of_lt (w.world.target_large i))
    (Subset.refl (allReps w.world.A (m+1) (w.world.target i)))
    (w.chosenSet a) (fun _ => w.pos_chosen e) (fun _ => w.transversal e)
  rwa [w.card_chosen (w.P.run_info e).1] at t

end Site

end
end RichBasis.Rising
