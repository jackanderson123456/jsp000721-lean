import RichBasis.Wide.Set

/-!
# An upper bound on an entire progression

A fixed high key other than the pin key has only finitely many
possible anchors. Its test label specifies an arithmetic progression,
and the same finite set meets every representation throughout it.
-/

namespace RichBasis.Wide

open Finset Filter Powers
noncomputable section
variable {m : ℕ}

open Size
open scoped Classical

namespace World
variable (w : World m)

open Threshold

def stockSet (u : Ordinary m) : Finset ℕ :=
  univ.image (fun j : w.P.Stock × Fin w.P.K => w.fixed u.val j.1 + w.d*j.2.val)

theorem support {n : ℕ} (u : Ordinary m) (e : stamp m (m+1) n = red m + post u.val)
    {T : Multiset ℕ} (t : T ∈ allReps w.A (m+1) n) :
    T.card = m+1 ∧ ∃ x ∈ w.stockSet u, x ∈ T := by
  obtain ⟨b,k,s⟩ := mem_allReps.mp t
  obtain ⟨f,r⟩ := exists_bag _ (pad_size k)
  let B := {x | x ∈ bag f}
  have sub : B ⊆ insert 0 w.A := by
    intro x hx
    have h : x ∈ pad (m+1) T := r ▸ (show x ∈ bag f from hx)
    exact (pad_mem h).elim (fun p => .inr (b _ p)) Or.inl
  have hb : w.layout.In B := fun _ h => Layout.in_pad Set.Subset.rfl _ (sub h)
  have hf : Gives False B univ f n :=
    ⟨fun i _ => bag_mem.mpr ⟨i,rfl⟩,by rw [← bag_sum,r,pad_sum,s],False.elim⟩
  obtain ⟨⟨x,hx,mem,_⟩,nz⟩ := Layout.read_test w.P.hm u.property.1 e hb hf
  have full : T.card = m+1 := by
    by_contra ne
    have z : 0 ∈ bag f := by
      rw [r,pad]
      exact Multiset.mem_add.mpr (.inr (Multiset.mem_replicate.mpr ⟨by omega,rfl⟩))
    obtain ⟨i,hi⟩ := bag_mem.mp z
    exact nz i hi
  refine ⟨full,x,?_,?_⟩
  · rcases mem with ⟨v,a,ha,rfl⟩|⟨eq,_⟩
    · exact mem_image.mpr ⟨(v,⟨a,ha⟩),mem_univ _,rfl⟩
    · exact (u.property.2 eq).elim
  · have h : x ∈ bag f := hx
    rw [r] at h
    refine (pad_mem h).resolve_right (fun t' => ?_)
    obtain ⟨i,hi⟩ := bag_mem.mp (show x ∈ bag f from hx)
    exact nz i (hi.trans t')

private theorem tuples (n : ℕ) : (ordered w.A m n).card ≤ (n+1)^(m-1) := by
  have hm := w.P.hm
  let i : Fin m := ⟨0,by omega⟩
  let l : Fin m := ⟨1,by omega⟩
  have ne : i ≠ l := by intro e; have : (0:ℕ) = 1 := congrArg Fin.val e; omega
  have c := two_free (Q := n+1) (ordered_sum w.A m n) i l ne
    (fun x => x i) (fun _ hx => Nat.lt_succ_of_le ((ordered_sum _ _ _).bound hx _))
    (fun _ _ _ _ e _ => e)
  rw [show m-1 = m-2+1 by omega,pow_succ']
  exact c

theorem upper {n : ℕ} (hn : 0 < n) (u : Ordinary m)
    (e : stamp m (m+1) n = red m + post u.val) :
    (allReps w.A (m+1) n).card ≤ (w.stockSet u).card * n^(m-1) := by
  let F := fun x => (ordered w.A m (n-x)).image (fun v => x ::ₘ bag v)
  have sub : allReps w.A (m+1) n ⊆ (w.stockSet u).biUnion F := by
    intro T t
    obtain ⟨k,x,hx,p⟩ := w.support u e t
    obtain ⟨b,_,hs⟩ := mem_allReps.mp t
    obtain ⟨U,rfl⟩ := Multiset.exists_cons_of_mem p
    rw [Multiset.card_cons] at k
    rw [Multiset.sum_cons] at hs
    obtain ⟨f,rfl⟩ := exists_bag U (show U.card = m by omega)
    refine mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨f,mem_ordered.mpr ⟨?_,?_⟩,rfl⟩⟩
    · intro i
      exact b _ (Multiset.mem_cons.mpr (.inr (bag_mem.mpr ⟨i,rfl⟩)))
    · rw [← bag_sum]
      omega
  have c (x) (hx : x ∈ w.stockSet u) : #(F x) ≤ n^(m-1) := by
    have hp : 0 < x := by
      obtain ⟨⟨v,k⟩,_,rfl⟩ := mem_image.mp hx
      exact (w.fixed_small u.val v 0 k.isLt).1
    exact card_image_le.trans ((w.tuples _).trans (Nat.pow_le_pow_left (by omega) _))
  have k := sum_le_sum c
  rw [sum_const,smul_eq_mul] at k
  exact (card_le_card sub).trans (card_biUnion_le.trans k)

theorem progression :
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ ∃ F : Finset ℕ, ∀ j : ℕ,
      (∀ T ∈ allReps w.A (m+1) (a+d*j), T.card = m+1 ∧ ∃ x ∈ F, x ∈ T) ∧
      (allReps w.A (m+1) (a+d*j)).card ≤ F.card * (a+d*j)^(m-1) := by
  obtain ⟨u⟩ := ordinary_exists m
  let z := red m + post u.val - m • post (padKey m)
  refine ⟨point z 0 0,period m,(point_first z 0).1,period_pos _,w.stockSet u,fun j => ?_⟩
  have eq : stamp m (m+1) (point z 0 0+period m*j) = red m + post u.val := by
    have e := (tag_shift (code_period m) (point z 0 0) j).trans (point_tag z 0 0)
    rw [stamp,add_smul,add_comm (m • _),← add_assoc]
    change tag m _ + m • post (padKey m) = _
    rw [e]
    exact sub_add_cancel _ _
  exact ⟨fun _ h => w.support u eq h,w.upper (by have := point_first z 0; omega) u eq⟩

end World

end
end RichBasis.Wide
