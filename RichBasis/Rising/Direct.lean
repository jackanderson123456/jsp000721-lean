import RichBasis.Rising.Palette

/-!
# Identifying the selected points in a block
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

variable {i : ℕ} {a : P.Task} {d : P.Line} {v : ℕ} {x : ℝ}

theorem reset_hit (d : P.Line) (h : P.highlight i d.2.2) :
    P.reset d.2.1 + P.carry i d = 0 := by
  rcases d with ⟨j,g|z,k⟩
  · change -P.step + P.shine i k = 0
    rw [shine,if_pos h,neg_add_cancel]
  · exact add_zero _

theorem reset_miss (d d' : P.Line) (h : P.legal d) (h' : P.legal d')
    (g : d.2.1 = d'.2.1) (f : d.2.2 ≠ d'.2.2) (no : ¬ P.highlight i d.2.2) :
    P.reset d.2.1 + P.carry i d = -P.step := by
  rcases d with ⟨j,b|z,k⟩
  · change -P.step + P.shine i k = -P.step
    rw [shine,if_neg no,add_zero]
  · exact (f ((h.2.2 z rfl).trans (h'.2.2 z g.symm).symm)).elim

theorem unique_mark (e : P.run i = some a) {k : ℕ} (h : P.highlight i k) :
    ∀ (f : P.Route → ℕ),
      (∀ d, f (.inl d) = d.2.2) →
      (∀ p q, f (.inr (.inr (p,q))) = q.1.2.2) → f a.1 = k := by
  intro f hd hq
  rcases h with ⟨d,F,u,rfl⟩ | ⟨p,q,F,u,rfl⟩
  · rw [Option.some.inj (e.symm.trans u)]
    exact hd _
  · rw [Option.some.inj (e.symm.trans u)]
    exact hq _ _

def mark : P.Route → ℕ
  | .inl d => d.2.2
  | .inr (.inl _) => 0
  | .inr (.inr (_,q)) => q.1.2.2

theorem mark_eq (e : P.run i = some a) {k : ℕ} (h : P.highlight i k) :
    P.mark a.1 = k :=
  P.unique_mark e h _ (fun _ => rfl) (fun _ _ => rfl)

theorem far_carry {w : ℝ} (d : P.Line) (l : 6*peak m ≤ w) (u : w ≤ 14*peak m)
    (e : Near (turn m) x (w + P.carry i d) P.tol) :
    ¬ Candidate m (P.rad false) x := by
  have t := P.tol_le
  have s := P.s_small
  have b := wide_le m
  obtain ⟨f,g⟩ := P.carry_bounds i d
  exact P.far_clear l u (e.move (by linarith) (by linarith))

theorem pole_carry (d : P.Line)
    (e : Near (turn m) x (pole m + P.carry i d) P.tol) :
    ¬ Candidate m (P.rad false) x := by
  have b := peak_large P.hm
  have c := real_m P.hm
  exact P.far_carry d (by unfold pole; linarith) (by unfold pole; linarith) e

theorem current_clear (e : P.run i = some a) (k : P.keyOf d = P.active i)
    (f : Near (turn m) x (P.here i d.2.1 + P.carry i d) P.tol) :
    ¬ Candidate m (P.rad false) x := by
  rcases d with ⟨j,(u|_|g)|⟨⟨u,b⟩,_|l⟩,r⟩
  · apply P.pole_carry (P.batch j (.inl u) r) (i := i)
    change u = P.active i at k
    simpa only [here,owner,groupKey,Sum.elim_inl,id_eq,k,or_true,if_true,batch] using f
  · apply P.pole_carry (P.batch j (.inr none) r) (i := i)
    simpa only [here,owner,groupKey,Sum.elim_inl,Sum.elim_inr,true_or,if_true,batch] using f
  · exact P.far_carry (P.batch j (.inr (some g)) r)
      (P.nets.bounds g).1 (P.nets.bounds g).2 f
  · apply P.pole_carry (j,.inr ((u,b),none),r) (i := i)
    change u = P.active i at k
    simpa only [here,owner,Sum.elim_inr,k,or_true,if_true] using f
  · change u = P.active i at k
    change Near _ _ (P.itemAngle i u b l + 0) _ at f
    rw [add_zero] at f
    simp only [itemAngle,k,or_true,true_or,if_true,replaceZero,e,ne_eq,
      reduceCtorEq,not_false_eq_true,true_and] at f
    rcases l with _|⟨z,t⟩
    · have h : Near (turn m) x (pole m) P.tol := f
      have b' := peak_large P.hm
      have c := real_m P.hm
      exact P.far_clear (by unfold pole; linarith) (by unfold pole; linarith)
        (h.mono (by linarith [P.tol_le]))
    · exact P.toSize.avoids (P.nets.safe false z t.val t.isLt) f

theorem direct_zero {F : Finset ℕ} (e : P.run i = some (.inl d,F)) (hv : v ∈ F) :
    P.ideal i (d,v) = 0 := by
  have h : d.1 + 2 ≤ i := (P.run_info e).2.1
  have t : P.owner d.2.1 = P.active i := by rw [active,e]; rfl
  have f : P.flag i (P.indexOf (d,v)) := ⟨d,F,e,rfl,hv⟩
  rw [ideal,baseAngle,if_neg (show (P.indexOf (d,v)).1 ≠ i from
      (show d.1 ≠ i by omega)),if_pos (.inr t),if_pos f]
  exact P.reset_hit d (.inl ⟨d,F,e,rfl⟩)

theorem direct_hit (e : P.run i = some a) (h : P.legal d)
    (k : P.keyOf d = P.active i) (c : Candidate m (P.rad false) x)
    (near : Near (turn m) x (P.ideal i (d,v)) P.tol) :
    a.1 = .inl d ∧ v ∈ a.2 := by
  rw [ideal,baseAngle] at near
  split at near
  · exact (P.current_clear e k near c).elim
  rw [if_pos (.inr k)] at near
  split at near
  · rename_i markd
    obtain ⟨d',F,w,g,hv⟩ := markd
    have ok : P.legal d' := (P.run_info w).1.1.1
    have eq : d.2.2 = d'.2.2 := by
      by_contra bad
      have no : ¬ P.highlight i d.2.2 := fun r => bad (P.mark_eq w r).symm
      have same := congrArg (fun z : P.Index => z.2.1) g
      have miss := P.reset_miss d d' h ok same bad no
      change Near _ _ (P.reset d.2.1 + P.carry i d) _ at near
      rw [miss] at near
      exact P.diff_clear near c
    have z : d = d' := congrArg Prod.fst (P.index_eq (d,v) (d',v) g eq)
    rw [Option.some.inj (e.symm.trans w),z]
    exact ⟨rfl,hv⟩
  · exact (P.pole_carry d near c).elim

theorem tip_zero {p : Tip} {F : Finset ℕ}
    (e : P.run i = some (.inr (.inl p.1),F)) (h : p.2 ∈ F) :
    tone m (P.tipTone i p) = 0 := by
  rw [tipTone,if_pos ⟨_,e,h⟩,tone0]

theorem tip_hit {p : Tip} (e : P.run i = some a)
    (c : Candidate m (P.rad false) x)
    (near : Near (turn m) x (tone m (P.tipTone i p)) P.tol) :
    a.1 = .inr (.inl p.1) ∧ p.2 ∈ a.2 := by
  unfold tipTone at near
  split at near
  · rename_i g
    obtain ⟨F,t,h⟩ := g
    rw [Option.some.inj (e.symm.trans t)]
    exact ⟨rfl,h⟩
  have b := peak_large P.hm
  have u := real_m P.hm
  split at near <;> exact (P.far_clear (by unfold tone; norm_num; linarith)
    (by unfold tone; norm_num; linarith) (near.mono (by linarith [P.tol_le])) c).elim

end Design

end
end RichBasis.Rising
