import RichBasis.Wide.Set

/-!
# Enough anchors for every angle

At most one reserve block is being inspected in a broad test.
Consequently a full copy of the angular net is always available.
In the small central interval we use the designated offsets
themselves, or the zero assignments on untested keys.
-/

namespace RichBasis.Wide

open Finset Filter Powers
noncomputable section
variable {m : ℕ}

open Size
open scoped Classical

namespace World
variable (w : World m)

variable {u : Key m} {i : ℕ} {z δ : ℝ}

def quantity (i : ℕ) := if w.P.broad (w.P.run i) then w.P.W else w.P.t
def fee (i : ℕ) := if w.P.broad (w.P.run i) then w.M else w.R.fineGap

theorem quantity_le (i : ℕ) : w.quantity i ≤ w.P.t := by
  unfold quantity; split; exact w.P.tw; exact le_rfl

theorem dense_at (i : ℕ) : Dense m (w.fee i) (w.θ i) (slit m (w.P.radius i)) := by
  unfold fee Plan.radius Size.rad
  split
  · exact w.wide_dense i
  · exact w.fine_dense i

def Supply (i : ℕ) (u : Key m) (δ : ℝ) (t : ℕ) : Prop :=
  ∃ f : Fin t → ℕ, Function.Injective f ∧ ∀ j, f j ∈ w.A ∧
    tag m (f j) = post u ∧ f j ≤ 2*w.s.V i ∧
    Good m (w.P.radius i) (δ-wave (w.θ i) (f j))

theorem scale_down (h : w.Supply i u δ w.P.t) : w.Supply i u δ (w.quantity i) := by
  obtain ⟨f,hf,prop⟩ := h
  let g := Fin.castLE (w.quantity_le i)
  have gi : Function.Injective g := by
    intro a b e
    have h := congrArg Fin.val e
    exact Fin.ext h
  exact ⟨f ∘ g,hf.comp gi,fun j => prop (g j)⟩

theorem stock (hu : High u) (i : ℕ) (s : Fin w.P.t → w.P.Stock) (inj : Function.Injective s)
    (k : Fin w.P.t → ℕ) (hk : ∀ j, k j < w.P.K)
    (h : ∀ j x, Near (turn m) x
      (w.P.fixedAngle (w.P.run i) u (s j)+k j*w.P.step) w.P.tol →
      Good m (w.P.radius i) (δ-x)) :
    w.Supply i u δ (w.quantity i) := by
  apply w.scale_down
  refine ⟨fun j => w.fixed u (s j)+w.d*(k j),?_,fun j =>
    ⟨w.fixed_mem hu _ (hk j),w.fixed_tag _ _ _,(w.fixed_small u (s j) i (hk j)).2,
      h _ _ (w.fixed_track i u (s j) (hk j))⟩⟩
  exact fun a b e => inj (w.fixed_inj (hk a) (hk b) e)

theorem reserve_supply (hu : High u) (hδ : Near (turn m) δ z 0)
    (lo : -pole m ≤ z) (hi : z ≤ pole m) (out : Away (w.P.radius i) z) :
    w.Supply i u δ (w.quantity i) := by
  obtain ⟨q,k,hk,h⟩ := w.P.nets.cover (w.P.broad (w.P.run i)) z lo hi out
  obtain ⟨b,free⟩ := w.P.free_copy u (w.P.run i)
  apply w.stock hu i (fun j => .inr (b,q,j)) (by intro _ _ e; simpa using e)
    (fun _ => k) (fun _ => hk)
  intro j x hx
  rw [free] at hx
  exact h _ _ hδ hx

theorem quiet_supply (hu : High u) (hδ : Near (turn m) δ z 0)
    (lo : -(4*w.P.radius i/5) ≤ z) (hi : z ≤ 4*w.P.radius i/5)
    (ne : u ≠ w.P.key (w.P.run i)) :
    w.Supply i u δ (w.quantity i) := by
  apply w.stock hu i Sum.inl Sum.inl_injective (fun _ => 0) (fun _ => w.P.kpos)
  intro j x h
  rw [w.P.quiet_main u _ ne] at h
  have t := w.P.radius_pos i
  simp only [Nat.cast_zero,zero_mul,zero_add] at h
  exact w.P.central (b := w.P.broad (w.P.run i)) hδ lo hi
    (by change -(w.P.radius i/20) ≤ 0; linarith)
    (by change 0 ≤ w.P.radius i/20; linarith) h

theorem fixed_supply (u : Ordinary m) (f : w.P.Cross) (hδ : Near (turn m) δ z 0)
    (lo : -(4*w.P.radius i/5) ≤ z) (hi : z ≤ 4*w.P.radius i/5)
    (e : w.P.run i = .inl (u,.inl f)) :
    w.Supply i u.val δ (w.quantity i) := by
  apply w.stock u.property.1 i Sum.inl Sum.inl_injective (fun j => (f j).val) (fun _ => (f _).isLt)
  intro j x h
  simp only [e,Plan.fixedAngle,Plan.mainAngle,Plan.key,if_true,neg_add_cancel] at h
  have t := w.P.radius_pos i
  exact w.P.central (b := w.P.broad (w.P.run i)) hδ lo hi
    (by change -(w.P.radius i/20) ≤ 0; linarith)
    (by change 0 ≤ w.P.radius i/20; linarith) h

theorem mobile_supply (g : w.P.Group) (f : w.P.CrossP) (hδ : Near (turn m) δ z 0)
    (lo : -(4*w.P.radius i/5) ≤ z) (hi : z ≤ 4*w.P.radius i/5)
    (e : w.P.run i = .inr (g,f)) : w.Supply i (pinKey m) δ (w.quantity i) := by
  have age := w.P.age_lt e
  apply w.scale_down
  refine ⟨fun j => w.mobile (w.P.age i) g j + w.d*(f j).val,?_,?_⟩
  · exact fun a b h => w.mobile_inj (f a).isLt (f b).isLt h
  · intro j
    refine ⟨w.mobile_mem _ _ _ (f j).isLt,w.mobile_tag _ _ _ _,
      (w.old_mobile g j age (f j).isLt).2,?_⟩
    have h := w.mobile_track age.le g j (f j).isLt
    simp only [Plan.mobileAngle,if_neg age.ne,e,and_self,if_true,neg_add_cancel] at h
    have t := w.P.radius_pos i
    exact w.P.central (b := w.P.broad (w.P.run i)) hδ lo hi
      (by change -(w.P.radius i/20) ≤ 0; linarith)
      (by change 0 ≤ w.P.radius i/20; linarith) h

theorem broad_supply (u : Ordinary m) (v : w.P.Stock) (l : Fin (windowCount m))
    (hδ : Near (turn m) δ z 0) (lo : -(4*w.P.radius i/5) ≤ z)
    (hi : z ≤ 4*w.P.radius i/5) (e : w.P.run i = .inl (u,.inr (v,l))) :
    w.Supply i u.val δ (w.quantity i) := by
  have b : w.P.broad (w.P.run i) = true := by rw [e]; rfl
  rw [quantity,if_pos b]
  let f := fun j : Fin w.P.W => w.P.mid l + j.val
  have inc : Function.Injective f := fun _ _ eq => Fin.ext (Nat.add_left_cancel eq)
  refine ⟨fun j => w.fixed u.val v + w.d*f j,(w.offset_inj _).comp inc,?_⟩
  intro j
  obtain ⟨hk,x,y⟩ := w.P.broad_close l j
  refine ⟨w.fixed_mem u.property.1 _ hk,w.fixed_tag _ _ _,(w.fixed_small u.val v i hk).2,?_⟩
  have h := w.fixed_track i u.val v hk
  simp only [e,Plan.fixedAngle,and_self,if_true] at h
  rw [Plan.radius,b] at lo hi ⊢
  exact w.P.central hδ lo hi x y h

theorem supply (hu : High u) (i : ℕ) (δ : ℝ) :
    w.Supply i u δ (w.quantity i) := by
  obtain ⟨z,l,h,r⟩ := Near.center (turn_pos w.P.hm) δ
  by_cases a : Away (w.P.radius i) z
  · apply w.reserve_supply hu r _ _ a <;> unfold turn pole at * <;> linarith
  unfold Away at a
  push Not at a
  by_cases ne : u ≠ w.P.key (w.P.run i)
  · exact w.quiet_supply hu r a.1 a.2 ne
  push Not at ne
  rw [ne]
  cases e : w.P.run i with
  | inl k =>
    rcases k with ⟨v,f|⟨s,q⟩⟩
    · exact w.fixed_supply v f r a.1 a.2 e
    · exact w.broad_supply v s q r a.1 a.2 e
  | inr k =>
    obtain ⟨g,f⟩ := k
    exact w.mobile_supply g f r a.1 a.2 e

end World

end
end RichBasis.Wide
