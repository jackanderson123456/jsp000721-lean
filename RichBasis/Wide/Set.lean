import RichBasis.Wide.Tracks
import RichBasis.Wide.Swaps

/-!
# Definition of the set of summands

Every high key has a fixed stock of blocks. The pin key also has
moving blocks. Low keys have just one block, plus band packets
which are allowed only away from the phase needed for deletion.
-/

namespace RichBasis.Wide

open Finset Filter Powers
noncomputable section
variable {m : ℕ}

open Size
open scoped Classical

namespace World
variable (w : World m)

def Heavy (u : Key m) (x : ℕ) : Prop :=
  (∃ v, ∃ k < w.P.K, x = w.fixed u v + w.d*k) ∨
  (u = pinKey m ∧ ∃ j g v, ∃ k < w.P.pinLen, x = w.mobile j g v + w.d*k)

def pivot : Fin m := ⟨0,by have := w.P.hm; omega⟩

def phase (i x : ℕ) := wave (w.θ i) x - wave (w.θ i) (w.target i)

def coord (i : ℕ) (j : Fin m) (x : ℕ) :=
  wave (w.θ i) x - if j = w.pivot then wave (w.θ i) (w.target i) else 0

def radiusAt (i : ℕ) (j : Fin m) : ℝ :=
  if j = w.pivot then w.P.radius i else slit m (w.P.radius i)

def Pattern (i : ℕ) (j : Fin m) (x : ℕ) : Prop :=
  Near (turn m) (w.coord i j x) 0 (w.radiusAt i j) ∨
  Near (turn m) (w.coord i j x) (hub m) 1

def OpenAt (i : ℕ) (j : Fin m) (x : ℕ) : Prop :=
  m*x+100*(m*w.s.U i) ≤ w.s.N i ∨ w.s.N i+10*w.s.U i ≤ x ∨
    (m*x ≤ w.s.N i + 20*w.s.U i ∧ w.Pattern i j x)

def Stripe (j : Fin m) (x : ℕ) : Prop := ∀ i, w.OpenAt i j x

def bias (i : ℕ) (u : Key m) := if side u then w.s.G i else 0

def ZoneAt (i : ℕ) (u : Key m) (l : Fin (m+1)) (x : ℕ) : Prop :=
  if l = 0 then
    w.s.D i ≤ x+m*w.bias i u+113*w.s.U i ∧
    x+m*w.bias i u ≤ w.s.D i + 14*w.s.U i ∧
    ¬Near (turn m) (w.phase i x - wave (w.θ i) (anchor u)) (peak m) (1/5)
  else
    w.s.D i+w.bias i u ≤ x ∧ x ≤ w.s.D i+w.bias i u+w.s.V i ∧
    Near (turn m) (wave (w.θ i) x) 0 (slit m 1)

def Zone (b : Bit m) (x : ℕ) : Prop := ∃ i, w.ZoneAt i b.1 b.2 x

def layout : Layout m := ⟨w.P.K,w.d,w.Heavy,w.Stripe,w.Zone⟩

abbrev A := w.layout.set

theorem low_mem {u : Key m} (hu : ¬High u) {k : ℕ} (hk : k < w.P.K) :
    anchor u + w.d*k ∈ w.A :=
  w.layout.put_low hu (w.low_small u 0 hk).1
    ((tag_shift w.cd _ _).trans (anchor_spec u).2.2) hk rfl

theorem fixed_mem {u : Key m} (hu : High u) (v : w.P.Stock) {k : ℕ} (hk : k < w.P.K) :
    w.fixed u v + w.d*k ∈ w.A :=
  w.layout.put_heavy hu (w.fixed_small u v 0 hk).1 (w.fixed_tag _ _ _) (.inl ⟨v,k,hk,rfl⟩)

theorem mobile_mem (j : ℕ) (g : w.P.Group) (v : Fin w.P.t) {k : ℕ} (hk : k < w.P.pinLen) :
    w.mobile j g v + w.d*k ∈ w.A :=
  w.layout.put_heavy (pin_high m) (by
    have := w.mobile_range j g v hk
    have := w.s.upos j
    omega) (w.mobile_tag _ _ _ _) (.inr ⟨rfl,j,g,v,k,hk,rfl⟩)

theorem least : ¬ Basis w.A m :=
  Layout.least w.P.hm (fun L =>
    ⟨_,(w.target_large L).le,_,w.P.key_high _,w.target_tag L⟩) _

theorem phase_sub {x n : ℕ} (i : ℕ) (h : x ≤ n) :
    w.phase i (n-x) = w.phase i n - wave (w.θ i) x := by
  rw [phase,phase,wave_sub _ h]; ring

theorem sum_coord (i : ℕ) (f : Fin m → ℕ) :
    ∑ j, w.coord i j (f j) = w.phase i (∑ j, f j) := by
  simp [coord,phase,wave_sum,sum_sub_distrib]

theorem stripe_local {i x : ℕ} {j : Fin m} (lo : w.s.V i ≤ x)
    (hi : x ≤ w.s.U (i+1)) (h : w.OpenAt i j x) : w.Stripe j x := by
  intro k
  rcases lt_trichotomy k i with l|e|t
  · have := w.s.earlier l
    have := w.s.un k
    exact .inr (.inl (by omega))
  · exact e.symm ▸ h
  · have up := Nat.mul_le_mul_left m (hi.trans (w.s.umono.monotone t))
    have := w.s.geq k
    have := w.s.gd k
    have := w.s.dn k
    exact .inl (by omega)

end World

end
end RichBasis.Wide
