import RichBasis.Powers.Choices
import RichBasis.Powers.Intervals

/-!
# Counting on arms

Away from the exceptional interval we can always use the
arms. In that interval a single unrestricted arm suffices.
-/

namespace RichBasis.Powers

open Finset
noncomputable section
variable {m : ℕ}
variable {n a i : ℕ} {s : Special m}

def Free (z : Label m) (p : Fin m) : Prop :=
  ¬ (z.2.1 p = rho p ∧ z.2.2 p = 0)

theorem some_free {z : Label m} (c : Core z) (ne : z ≠ red m) :
    ∃ p : Fin m, Free z p := by
  by_contra! h
  apply ne
  have e (p) : z.2.1 p = rho p ∧ z.2.2 p = 0 := by
    by_contra he
    exact h p he
  exact Prod.ext c.1 (Prod.ext (funext fun j => (e j).1) (funext fun j => (e j).2))

theorem via_low (hm : 2 ≤ m) (ha : a ∈ A m) (ts : tag m a = label s)
    (c : Core (stamp m m n)) (lo : 10*scale m i ≤ n) (hi : n ≤ 20*scale m (i+1))
    (low : n + 4*slack m i ≤ center m i) : Count m (n+a) i := by
  obtain ⟨b,f,p⟩ := low_box hm lo hi low
  apply choices (b := b) hm (axis (stamp m m n)) ⟨0,by omega⟩ ha (axis_inj c)
    (fun j => by rw [ts]; exact arm_not_special hm (axis_arm c j) s) (sum_axes c)
  · intro j _ x h u e
    obtain ⟨hp,hs⟩ := f x h u
    exact arm_mem c hp e (fun _ _ => hs)
  · intro y h u
    obtain ⟨le,hp,hs⟩ := p y h u
    exact ⟨le,fun e => arm_mem c hp e (fun _ _ => hs)⟩

theorem via_high (hm : 2 ≤ m) (ha : a ∈ A m) (ts : tag m a = label s)
    (c : Core (stamp m m n)) (lo : 10*scale m i ≤ n) (hi : n ≤ 20*scale m (i+1))
    (p : Fin m) (high : center m i + 4*slack m i ≤ n ∨ Free (stamp m m n) p) :
    Count m (n+a) i := by
  apply choices (b := tick m i) hm (axis (stamp m m n)) p ha (axis_inj c)
    (fun j => by rw [ts]; exact arm_not_special hm (axis_arm c j) s) (sum_axes c)
  · intro j _ x h u e
    exact arm_mem c (by omega) e (fun _ _ => small_safe h.le u)
  · intro y _ u
    obtain ⟨le,hp,hs⟩ := high_box lo hi u
    exact ⟨le,fun e => arm_mem c hp e (fun q r => hs
      (high.resolve_right (fun no => no ⟨q,r⟩)))⟩

theorem via_arms (hm : 2 ≤ m) (ha : a ∈ A m) (ts : tag m a = label s)
    (c : Core (stamp m m n)) (lo : 10*scale m i ≤ n) (hi : n ≤ 20*scale m (i+1))
    (good : stamp m m n ≠ red m ∨ n + 4*slack m i ≤ center m i ∨
      center m i + 4*slack m i ≤ n) : Count m (n+a) i := by
  rcases good with ne|l|h
  · obtain ⟨p,hp⟩ := some_free c ne
    exact via_high hm ha ts c lo hi p (.inr hp)
  · exact via_low hm ha ts c lo hi l
  · exact via_high hm ha ts c lo hi ⟨0,by omega⟩ (.inl h)

end
end RichBasis.Powers
