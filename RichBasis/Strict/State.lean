import RichBasis.Strict.Locked

/-!
# A descending chain with the strict coverage property
-/

namespace RichBasis.Strict

open Finset Threshold
noncomputable section
open scoped Classical

variable {h n a D N L : ℕ} {A B : Set ℕ}

structure State (A : Set ℕ) (h L : ℕ) where
  set : Set ℕ
  sub : set ⊆ A
  pos : ∀ a ∈ set, 0 < a
  R : ℕ
  tail : ∀ a ∈ A, R < a → a ∈ set
  cover : ∀ n ≥ L, Covers set h n

theorem begin_state (S : Feasible A h) (hh : 2 ≤ h) :
    ∃ L, Nonempty (State A h L) := by
  obtain ⟨D,U,_,_,_,hd,hu,_,q⟩ := S (h+1)
  refine ⟨U+U^D,⟨{
            set := {x ∈ A | 0 < x}
            sub := fun _ m => m.1
            pos := fun _ m => m.2
            R := 0
            tail := fun _ m p => ⟨m,p⟩
            cover := ?_ }⟩⟩
  intro n ln
  obtain ⟨x,hx⟩ := get_cand q (R := 0) (t := U) hh (by omega : U ≤ n)
    (cap_start h (by omega) hd) (by omega) hu (by omega)
  exact tuple_covers (mem_cand.mp hx).1 (mem_cand.mp hx).2.1 (mem_cand.mp hx).2.2

namespace State

def Step (X Y : State A h L) (a i : ℕ) : Prop :=
  Y.set ⊆ X.set ∧ (∀ x ∈ X.set, x ≤ i → x ∈ Y.set) ∧
  (a ∈ X.set → ∃ n > i, Locked Y.set h a n)

theorem advance (S : Feasible A h) (hh : 2 ≤ h)
    (X : State A h L) (a i : ℕ) : ∃ Y, X.Step Y a i := by
  by_cases ha : a ∈ X.set
  · obtain ⟨E,ea,ez,rq,iq,C,k,p,hp,f,g⟩ := pass S hh (X.pos _ ha) X.R i
    let B : Set ℕ := {x ∈ X.set | E.retains C f x}
    have old (x) (hx : x ∈ X.set) (b : x ≤ E.q 0) : x ∈ B := ⟨hx,.inl b⟩
    have useZ (z) (v : z ∈ E.Z) : z ∈ B :=
      ⟨X.tail _ (ez _ v) (rq.trans_lt (E.large v)),.inr (.inl v)⟩
    have useA : E.a ∈ B := old _ (ea.symm ▸ ha) E.old
    have cover (n) (ln : L ≤ n) : Covers B h n := by
      rcases le_or_gt n (E.q 0) with sm|big
      · exact (X.cover n ln).move fun x hx b => old x hx (b.trans sm)
      by_cases e : n = E.y
      · rw [e]
        exact special_covers E useA useZ
      obtain ⟨x,hx,v⟩ := g n big e
      obtain ⟨m,t,d⟩ := mem_cand.mp hx
      exact tuple_covers (fun j => ⟨X.tail _ (m j).1 (m j).2,v j⟩) t d
    have tail (x) (m : x ∈ A) (b : E.y < x) : x ∈ B :=
      ⟨X.tail x m ((rq.trans_lt E.lower_y).trans b),.inr (.inr (.inl b))⟩
    let Y : State A h L :=
      ⟨B,fun _ m => X.sub m.1,fun _ m => X.pos _ m.1,E.y,tail,cover⟩
    refine ⟨Y,fun _ m => m.1,fun x hx b => old x hx (b.trans iq),fun _ =>
      ⟨E.y,iq.trans_lt E.lower_y,?_⟩⟩
    rw [← ea]
    exact E.locks C f fun _ m => m.2
  · exact ⟨X,Set.Subset.rfl,fun _ m _ => m,fun m => (ha m).elim⟩

end State

end
end RichBasis.Strict
