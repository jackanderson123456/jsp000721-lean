import RichBasis.Rising.Usable

/-!
# Supplying as many anchors as requested for all sufficiently late windows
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

variable {u : Key m} {t : ℕ}

theorem stock_phase (i : ℕ) (u : Key m) (l : w.P.Shelf) (v : ℕ)
    (ok : ¬(w.P.run i ≠ none ∧ u = w.P.active i ∧ l = none)) :
    w.P.ideal i (w.P.stock i u (w.P.goodType (w.P.table l)) l,v) = w.P.table l := by
  rw [ideal,baseAngle,if_pos (show (w.P.indexOf
    (w.P.stock i u (w.P.goodType (w.P.table l)) l,v)).1 = i from rfl)]
  change w.P.itemAngle i u (w.P.goodType (w.P.table l)) l + 0 = _
  simp only [itemAngle,replaceZero,if_neg ok,or_true,if_true,add_zero]

theorem stock_supply (h : t ≤ i) (hu : High u) (l : w.P.Shelf)
    (ok : ¬(w.P.run i ≠ none ∧ u = w.P.active i ∧ l = none)) :
    w.supply i t u (w.P.table l) := by
  let b := w.P.goodType (w.P.table l)
  let d := w.P.stock i u b l
  have g (v : Fin t) : v.val < cap m d.1 :=
    v.isLt.trans_le (h.trans ((Nat.le_succ i).trans (cap_big m i).1))
  refine ⟨fun j => w.val d j.val,fun j k z => Fin.ext (w.val_inj d (g j) (g k) z),?_⟩
  intro j
  have r : w.P.valid (d,j.val) := ⟨w.P.stock_ok hu i b l,g j⟩
  have a : w.val d j.val < w.s.V i := w.stock_small i u b l j.val
  refine ⟨w.val_pos d _,w.val_tag d _,by change w.val d j.val ≤ _; omega,
    .inl ⟨_,r,rfl,rfl⟩,?_⟩
  have f := w.val_near (q := (d,j.val)) (i := i) (le_refl _) r
  have eq : w.P.ideal i (d,j.val) = w.P.table l := w.stock_phase i u l j.val ok
  rw [eq] at f
  exact f.mono (by linarith [w.P.tpos])

theorem zero_supply (h : t ≤ i) (hu : High u)
    (a : ∀ a : w.P.Task, w.P.run i = some a → t ≤ w.P.source a.1) :
    w.supply i t u 0 := by
  by_cases b : w.P.run i ≠ none ∧ u = w.P.active i ∧ (none : w.P.Shelf) = none
  · obtain ⟨r,e⟩ := Option.ne_none_iff_exists'.mp b.1
    rw [b.2.1]
    exact w.row_supply e (a r e)
  · exact w.stock_supply h hu none b

theorem angle_supply (h : t ≤ i) (hu : High u)
    (a : ∀ a : w.P.Task, w.P.run i = some a → t ≤ w.P.source a.1) (δ : ℝ) :
    ∃ z, w.supply i t u z ∧ ∀ x, Near (turn m) x z w.P.tol →
      Good m (w.P.rad false) (δ-x) := by
  obtain ⟨z,l,r,b⟩ := Near.center (turn_pos w.P.hm) δ
  have lo : -pole m ≤ z := by unfold pole; unfold turn at l; linarith
  have hi : z ≤ pole m := by unfold pole; unfold turn at r; linarith
  by_cases f : Away (w.P.rad false) z
  · obtain ⟨g,k,y,c⟩ := w.P.nets.cover false z lo hi f
    let v : w.P.Shelf := some (g,⟨k,y⟩)
    exact ⟨_,w.stock_supply h hu v (by simp [v]),fun x => c δ x b⟩
  · unfold Away at f
    push Not at f
    have p := w.P.rad_pos false
    exact ⟨0,w.zero_supply h hu a,fun x e =>
      w.P.toSize.central b f.1 f.2 (by linarith) (by linarith) e⟩

theorem stored (h : t ≤ i)
    (a : ∀ a : w.P.Task, w.P.run i = some a → t ≤ w.P.source a.1) :
    w.world.Store i t := by
  refine ⟨h,?_⟩
  intro u hu δ
  obtain ⟨z,⟨f,g,e⟩,use⟩ := w.angle_supply h hu a δ
  refine ⟨f,g,?_⟩
  intro j
  obtain ⟨r,y,b,q,c⟩ := e j
  exact ⟨r,y,b,q,use _ c⟩

theorem stocked : w.world.Stocked := by
  intro t
  apply ((eventually_ge_atTop t).and (w.P.late t)).mono
  exact fun i z => w.stored z.1 z.2

end Site

end
end RichBasis.Rising
