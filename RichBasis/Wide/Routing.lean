import RichBasis.Wide.Schedule

/-!
# The tests single out their prescribed blocks
-/

namespace RichBasis.Wide

open Finset Filter Powers
noncomputable section
variable {m : ℕ}

open Size
open scoped Classical

namespace Plan
variable (P : Plan m)

variable {s : P.Stock} {j i k : ℕ} {x : ℝ}

theorem pole_clear (b : Bool) (hj : j ≤ 2*P.K) :
    Clear m (P.rad b) (pole m+j*P.step) := by
  have h := peak_large P.hm
  have t := real_m P.hm
  exact P.far hj (by unfold pole; linarith) (by unfold pole; linarith)

theorem fixed_cross (u : Ordinary m) (f : P.Cross) (hj : j < P.K)
    (h : Near (turn m) x
      (P.fixedAngle (.inl (u,.inl f)) u.val s + j*P.step) P.tol)
    (c : Candidate m (P.rad false) x) :
    ∃ l, s = .inl l ∧ j = (f l).val := by
  rcases s with l|⟨b,q,l⟩
  · simp only [fixedAngle,mainAngle,key,if_true] at h
    have ht := (f l).isLt
    exact ⟨l,rfl,P.fine_test (by omega) (by omega) h c⟩
  · exact (P.avoids (P.nets.safe false q j hj) h c).elim

theorem fixed_broad (u : Ordinary m) (v : P.Stock) (l : Fin (windowCount m))
    (hj : j < P.K)
    (h : Near (turn m) x
      (P.fixedAngle (.inl (u,.inr (v,l))) u.val s + j*P.step) P.tol)
    (c : Candidate m (P.rad true) x) :
    s = v ∧ -(2*wide m) ≤ -(P.mid l*P.step)+j*P.step ∧
      -(P.mid l*P.step)+j*P.step ≤ 2*wide m := by
  by_cases e : s = v
  · subst s
    simp only [fixedAngle,and_self,if_true] at h
    exact ⟨rfl,P.broad_test hj l h c⟩
  simp only [fixedAngle,true_and,if_neg e] at h
  rcases s with t|⟨b,q,t⟩
  · simp only [mainAngle,key,if_true] at h
    exact (P.avoids (P.pole_clear true (j := j) (by omega)) h c).elim
  · exact (P.avoids (P.nets.safe true q j hj) h c).elim

theorem fixed_not_moving (g : P.Group) (f : P.CrossP)
    (hj : j < P.K)
    (h : Near (turn m) x
      (P.fixedAngle (.inr (g,f)) (pinKey m) s + j*P.step) P.tol)
    (c : Candidate m (P.rad false) x) : False := by
  rcases s with t|⟨b,q,t⟩
  · simp only [fixedAngle,mainAngle,key,if_true] at h
    exact P.avoids (P.pole_clear false (j := j) (by omega)) h c
  · exact P.avoids (P.nets.safe false q j hj) h c

theorem mobile_cross {g g' : P.Group} {a : P.CrossP} (l : Fin P.t)
    (e : P.run i = .inr (g,a)) (hk : k < P.pinLen)
    (h : Near (turn m) x (P.mobileAngle i j g' l + k*P.step) P.tol)
    (c : Candidate m (P.rad false) x) :
    j = P.age i ∧ g' = g ∧ k = (a l).val := by
  have k2 : k ≤ 2*P.K := Nat.le_of_lt_succ hk
  by_cases t : j = i
  · rw [mobileAngle,if_pos t] at h
    cases g' with
    | none => exact (P.avoids (P.pole_clear false k2) h c).elim
    | some q =>
      obtain ⟨lo,hi⟩ := P.nets.bounds q
      exact (P.avoids (P.far k2 lo hi) h c).elim
  rw [mobileAngle,if_neg t,e] at h
  dsimp only at h
  split at h
  · rename_i p
    exact ⟨p.1,p.2,P.fine_test k2 (Nat.le_of_lt_succ (a l).isLt) h c⟩
  · exact (P.avoids (P.pole_clear false k2) h c).elim

theorem free_copy (u : Key m) (a : P.Code) :
    ∃ b : Bool, ∀ q l, P.fixedAngle a u (.inr (b,q,l)) = P.nets.reserve (P.broad a) q := by
  rcases a with ⟨v,f|⟨s,t⟩⟩|⟨g,k⟩
  · exact ⟨true,fun _ _ => rfl⟩
  · rcases s with s|⟨b,r,j⟩
    · exact ⟨true,by intros; simp [fixedAngle]⟩
    · exact ⟨!b,by intros; cases b <;> simp [fixedAngle]⟩
  · exact ⟨true,fun _ _ => rfl⟩

theorem quiet_main (u : Key m) (a : P.Code) (ne : u ≠ P.key a) (l : Fin P.t) :
    P.fixedAngle a u (.inl l) = 0 := by
  rcases a with ⟨v,f|⟨s,t⟩⟩|⟨g,k⟩ <;> simp [fixedAngle,mainAngle,key] at ne ⊢ <;> simp [ne]

end Plan

end
end RichBasis.Wide
