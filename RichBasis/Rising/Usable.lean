import RichBasis.Rising.Active

/-!
# Every element on a scheduled list is usable for counting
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

variable {a : w.P.Task} {u : Key m} {d : w.P.Line} {p : Tip} {q : w.P.Cell}

def available (i : ℕ) (u : Key m) (x : ℕ) (z : ℝ) : Prop :=
  0 < x ∧ tag m x = post u ∧ x ≤ 2*w.s.V i ∧ w.heavy u x ∧
    Near (turn m) (wave (w.θ i) x) z w.P.tol

theorem earlier_bound (h : j < i) {x : ℕ} (g : x ≤ 2*w.s.N j) : x ≤ 2*w.s.V i := by
  have := w.s.earlier h; omega

theorem row_available (e : w.P.run i = some a) (hv : v ∈ a.2) :
    w.available i (w.P.active i) (w.row a.1 v) 0 := by
  obtain ⟨ok,l,_⟩ := w.P.run_info e
  have r := ok.2.mem hv
  have z := w.P.tpos
  rw [Design.active,e]
  rcases a with ⟨d | j | ⟨p,q⟩,F⟩
  · have h : w.P.legal d := ok.1.1
    have b : w.P.valid (d,v) := ⟨h,r⟩
    change d.1+2 ≤ i at l
    refine ⟨w.val_pos _ _,w.val_tag _ _,w.earlier_bound (j := d.1) (by omega)
      (w.val_bound h v),.inl ⟨_,b,rfl,rfl⟩,?_⟩
    have f := w.val_near (q := (d,v)) (by change d.1 ≤ i; omega) b
    rw [w.P.direct_zero e hv] at f
    exact f.mono (by linarith)
  · have b : tipOK m (j,v) := ⟨ok.1,r⟩
    change j + 2 ≤ i at l
    refine ⟨w.point_pos j (some none) v,w.tip_tag (j,v),w.earlier_bound (j := j)
      (by omega) (w.tip_bound (j,v)),.inr (.inl ⟨rfl,_,b,rfl⟩),?_⟩
    have f := w.tip_near (p := (j,v)) (by change j ≤ i; omega) b
    rw [w.P.tip_zero (p := (j,v)) e hv] at f
    exact f.mono (by linarith)
  · have h : tipOK m p := ok.1.1
    have b : w.P.ordinary q := ok.1.2
    change w.P.topAge p q + 2 ≤ i at l
    refine ⟨w.link_pos h q v,w.link_tag h q v,w.earlier_bound (j := w.P.topAge p q)
      (by omega) (w.link_bound h b v),.inr (.inr ⟨rfl,_,_,_,h,b,r,rfl⟩),?_⟩
    have f := w.link_near (v := v) (i := i) h b (by omega) r
    rw [w.P.merged_zero e hv] at f
    exact f

theorem row_inj (h : w.P.allowed a) : Set.InjOn (w.row a.1) (↑a.2 : Set ℕ) := by
  intro x hx y hy eq
  have r := h.2.mem hx
  have s := h.2.mem hy
  rcases a with ⟨d | j | ⟨p,q⟩,F⟩
  · exact w.val_inj d r s eq
  · exact w.point_inj j (some none) r s eq
  · exact w.link_inj (p := p) h.1.1 q r s eq

def supply (i t : ℕ) (u : Key m) (z : ℝ) : Prop :=
  ∃ f : Fin t → ℕ, Function.Injective f ∧ ∀ j, w.available i u (f j) z

theorem row_supply {t : ℕ} (e : w.P.run i = some a) (h : t ≤ w.P.source a.1) :
    w.supply i t (w.P.active i) 0 := by
  have ok := (w.P.run_info e).1
  have b : t ≤ #a.2 := by rw [ok.2.2]; omega
  let f := fun j : Fin t => a.2.orderEmbOfFin rfl (Fin.castLE b j)
  have g (j : Fin t) : f j ∈ a.2 := a.2.orderEmbOfFin_mem _ _
  refine ⟨fun j => w.row a.1 (f j),?_,fun j => w.row_available e (g j)⟩
  intro j k eq
  have z : f j = f k := w.row_inj ok (g _) (g _) eq
  have y := (a.2.orderEmbOfFin rfl).injective z
  have z' := congrArg Fin.val y
  exact Fin.ext z'

end Site

end
end RichBasis.Rising
