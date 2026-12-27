import RichBasis.Rising.Values

/-!
# Size and separation of anchors at one age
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

variable {p : Tip} {q : w.P.Cell} {d : w.P.Line}

theorem tall (j : ℕ) (e : w.P.Kind) (v : ℕ)
    (h : w.units e = (ratioN m+3)*Wide.factor m) :
    w.s.N j + 3*w.s.U j ≤ w.pointAt j e v ∧
    w.pointAt j e v ≤ w.s.N j + 4*w.s.U j := by
  have b := w.raw_small j e v
  have := w.s.vu j
  have eq : w.s.V j*w.units e = w.s.N j + 3*w.s.U j := by
    rw [h,w.s.ratio,Scales.U]; ring
  rw [pointAt,eq]; omega

theorem tip_band (p : Tip) :
    w.s.N p.1 + 3*w.s.U p.1 ≤ w.tip p ∧ w.tip p ≤ w.s.N p.1 + 4*w.s.U p.1 :=
  w.tall _ (some none) _ rfl

theorem tip_bound (p : Tip) : w.tip p ≤ 2*w.s.N p.1 := by
  have := w.tip_band p
  have := w.s.un p.1
  omega

theorem upper (j v : ℕ) :
    w.s.N j + 3*w.s.U j ≤ w.base j (.inl (.inr none)) v ∧
    w.base j (.inl (.inr none)) v ≤ w.s.N j + 4*w.s.U j :=
  w.tall _ (some (some (.inl (.inr none)))) _ rfl

theorem lower (j : ℕ) (g : Fin w.P.nets.q) (v : ℕ) :
    55*w.s.U j ≤ w.base j (.inl (.inr (some g))) v ∧
    w.base j (.inl (.inr (some g))) v ≤ 56*w.s.U j := by
  let e : w.P.Kind := some (some (.inl (.inr (some g))))
  have eq : w.s.V j*w.units e = 55*w.s.U j := by
    change w.s.V j*(55*Wide.factor m) = _
    rw [Scales.U]; ring
  have := w.raw_small j e v
  have := w.s.vu j
  change 55*w.s.U j ≤ w.pointAt j e v ∧ w.pointAt j e v ≤ 56*w.s.U j
  rw [pointAt,eq]; omega

theorem plain (j : ℕ) (e : w.P.Stem) (v : ℕ) (h : w.units (some (some e)) = 0) :
    w.base j e v < w.s.V j := by
  rw [base,pointAt,h,mul_zero,add_zero]
  exact (w.raw_small _ _ _).2

theorem small (j : ℕ) (u : Key m) (v : ℕ) :
    w.base j (.inl (.inl u)) v < w.s.V j := w.plain _ _ _ rfl

theorem bank_small (j : ℕ) (u : Key m) (b : Bool) (v : ℕ) :
    w.val (w.P.bank j u b) v < w.s.V j := by
  change w.base j (.inr ((u,b),none)) v + 0 < _
  rw [add_zero]
  exact w.plain _ _ _ rfl

theorem stock_small (j : ℕ) (u : Key m) (b : Bool) (l : w.P.Shelf) (v : ℕ) :
    w.val (w.P.stock j u b l) v < w.s.V j := by
  change w.base j (.inr ((u,b),some l)) v + 0 < _
  rw [add_zero]
  exact w.plain _ _ _ rfl

theorem bump_bound (h : w.P.legal d) : w.bump d ≤ 2*w.s.U d.1 := by
  rcases d with ⟨j,g|z,k⟩
  · exact (w.offset_bounds k).2.trans (Nat.mul_le_mul_left _ (w.s.umono.monotone h.2.1))
  · exact Nat.zero_le _

theorem base_band (j : ℕ) (e : w.P.Stem) (v : ℕ) :
    w.base j e v ≤ 56*w.s.U j ∨
    (w.P.owner e = pinKey m ∧ w.s.N j + 3*w.s.U j ≤ w.base j e v ∧
       w.base j e v ≤ w.s.N j + 4*w.s.U j) := by
  have := w.s.vu j
  rcases e with (u|_|g)|z
  · left; have := w.small j u v; omega
  · exact .inr ⟨rfl,w.upper j v⟩
  · exact .inl (w.lower j g v).2
  · left; have := w.plain j (.inr z) v rfl; omega

theorem val_band (h : w.P.legal d) (v : ℕ) :
    w.val d v ≤ 58*w.s.U d.1 ∨
    (w.P.keyOf d = pinKey m ∧ w.s.N d.1 + 3*w.s.U d.1 ≤ w.val d v ∧
      w.val d v ≤ w.s.N d.1 + 6*w.s.U d.1) := by
  rw [val]
  have := w.bump_bound h
  rcases w.base_band d.1 d.2.1 v with b|⟨a,b,c⟩
  · left; omega
  · exact .inr ⟨a,by omega,by omega⟩

theorem val_bound (h : w.P.legal d) (v : ℕ) : w.val d v ≤ 2*w.s.N d.1 := by
  have := w.s.un d.1
  rcases w.val_band h v with b|⟨a,b,c⟩ <;> omega

theorem ordinary_bound (h : w.P.ordinary q) : w.val q.1 q.2 ≤ 58*w.s.U q.1.1 :=
  (w.val_band h.1.1 _).resolve_right fun r => h.2 r.1

theorem mate_small (p : Tip) (q : w.P.Cell) (v : ℕ) :
    w.val (w.P.mate p q) v < w.s.V (w.P.topAge p q - 1) :=
  w.bank_small _ _ _ _

theorem mate_old (h : tipOK m p) (q : w.P.Cell) (v : ℕ) :
    w.val (w.P.mate p q) v < w.s.V (w.P.topAge p q) :=
  (w.mate_small p q v).trans (w.s.vmono (by have := h.1; unfold topAge; omega))

end Site

end
end RichBasis.Rising
