import RichBasis.Threshold.Pin

/-!
# Finite stages with a common coverage threshold

A state has only changed the original set on a finite prefix. Each
stage preserves a growing prefix, so its cover of an integer n is
permanent once that prefix reaches n.
-/

namespace RichBasis.Threshold

open Finset ComplexConjugate
noncomputable section

open scoped Classical

variable {h n a z D N L : ℕ} {A B : Set ℕ}

def Covers (B : Set ℕ) (h n : ℕ) : Prop :=
  ∃ T : Multiset ℕ, (∀ u ∈ T, u ∈ B) ∧ T.card = h ∧ T.sum = n

theorem Covers.move (e : Covers B h n) (sm : ∀ x ∈ B, x ≤ n → x ∈ A) :
    Covers A h n := by
  obtain ⟨T,m,c,s⟩ := e
  exact ⟨T,fun u hu => sm u (m u hu) ((Multiset.le_sum_of_mem hu).trans s.le),c,s⟩

theorem special_covers (hh : 1 ≤ h) (ha : a ∈ B) (hz : z ∈ B) :
    Covers B h (a+(h-1)*z) := by
  refine ⟨special h a z,?_,special_len hh,special_sum⟩
  intro u hu
  rcases special_mem hu with rfl|rfl
  · exact ha
  · exact hz

theorem tuple_covers {x : Tuple h} (m : ∀ i, x i ∈ B) (s : ∑ i, x i = n) :
    Covers B h n := by
  refine ⟨bag x,?_,bag_card _,(bag_sum _).trans s⟩
  intro u hu
  obtain ⟨i,rfl⟩ := bag_mem.mp hu
  exact m i

structure State (A : Set ℕ) (h L : ℕ) where
  set : Set ℕ
  sub : set ⊆ A
  pos : ∀ a ∈ set, 0 < a
  R : ℕ
  tail : ∀ a ∈ A, R < a → a ∈ set
  cover : ∀ n ≥ L, Covers set h n

theorem begin_state (S : Supply A h D N) (hh : 2 ≤ h) :
    Nonempty (State A h (N+(h+1)^D)) := by
  refine ⟨{ set := {x ∈ A | 0 < x}
            sub := fun _ m => m.1
            pos := fun _ m => m.2
            R := 0
            tail := fun _ m p => ⟨m,p⟩
            cover := ?_ }⟩
  intro n ln
  obtain ⟨x,hx⟩ := S.obtain_tuple (R := 0) (t := h+1) hh (by omega : N ≤ n)
    (by omega) le_rfl (by omega)
  exact tuple_covers (mem_fresh.mp hx).1 (mem_fresh.mp hx).2

namespace State

def Step (X Y : State A h L) (a i : ℕ) : Prop :=
  Y.set ⊆ X.set ∧ (∀ x ∈ X.set, x ≤ i → x ∈ Y.set) ∧
  (a ∈ X.set → ∃ z > i, Pins Y.set h a z)

theorem advance (S : Supply A h D N) (hd : 1 ≤ D) (hh : 2 ≤ h)
    (X : State A h L) (a i : ℕ) : ∃ Y, X.Step Y a i := by
  by_cases ha : a ∈ X.set
  · obtain ⟨E,ea,ez,rq,iq,C,k,p,hp,f,g⟩ := pass S hd hh (X.pos _ ha) X.R i
    let B : Set ℕ := {x ∈ X.set | E.retains C f x}
    have old (x) (hx : x ∈ X.set) (b : x ≤ E.q 0) : x ∈ B := ⟨hx,.inl b⟩
    have rz := rq.trans_lt E.large_z
    have useZ : E.z ∈ B := ⟨X.tail _ ez rz,.inr (.inl rfl)⟩
    have useA : E.a ∈ B := old _ (ea.symm ▸ ha) E.old
    have cover (n) (ln : L ≤ n) : Covers B h n := by
      rcases le_or_gt n (E.q 0) with sm|big
      · exact (X.cover n ln).move fun x hx b => old x hx (b.trans sm)
      by_cases e : n = E.y
      · rw [e]
        exact special_covers (by omega) useA useZ
      obtain ⟨x,hx,v⟩ := g n big e
      obtain ⟨m,t⟩ := mem_fresh.mp hx
      exact tuple_covers (fun j => ⟨X.tail _ (m j).1 (m j).2,v j⟩) t
    have tail (x) (m : x ∈ A) (b : E.y < x) : x ∈ B :=
      ⟨X.tail x m ((rz.trans_le E.lower_y).trans b),.inr (.inr (.inl b))⟩
    let Y : State A h L :=
      ⟨B,fun _ m => X.sub m.1,fun _ m => X.pos _ m.1,E.y,tail,cover⟩
    refine ⟨Y,fun _ m => m.1,fun x hx b => old x hx (b.trans iq),fun _ =>
      ⟨E.z,iq.trans_lt E.large_z,?_⟩⟩
    rw [← ea]
    exact E.pins C f fun _ m => m.2
  · exact ⟨X,Set.Subset.rfl,fun _ m _ => m,fun m => (ha m).elim⟩

end State

end
end RichBasis.Threshold
