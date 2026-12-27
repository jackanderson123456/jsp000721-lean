import RichBasis.Rising.Links
import RichBasis.Rising.Exceptional

/-!
# Every allowed test restricts all high anchors to its list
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

variable {a : w.P.Task} {d : w.P.Line} {p : Tip} {q : w.P.Cell}

def heavy (u : Key m) (x : ℕ) : Prop :=
  (∃ q : w.P.Cell, w.P.valid q ∧ w.P.keyOf q.1 = u ∧ x = w.val q.1 q.2) ∨
  (u = pinKey m ∧ ∃ p : Tip, tipOK m p ∧ x = w.tip p) ∨
  (u = pinKey m ∧ ∃ (p : Tip) (q : w.P.Cell) (v : ℕ),
    tipOK m p ∧ w.P.ordinary q ∧ v < cap m (w.P.topAge p q - 1) ∧ x = w.link p q v)

def world : World m where
  P := w.P
  s := w.s
  θ := w.θ
  key := w.P.active
  key_high := w.P.active_high
  M := w.R.fineGap
  mp := w.R.finePos
  dense_at := w.dense_at
  offset := w.offset
  low j := (w.offset_bounds j).1
  up j := (w.offset_bounds j).2
  cd := w.cd
  low_track := w.low_track
  Heavy := w.heavy

def row : w.P.Route → ℕ → ℕ
  | .inl d, v => w.val d v
  | .inr (.inl j), v => w.tip (j,v)
  | .inr (.inr (p,q)), v => w.link p q v

theorem target_le (i : ℕ) : w.world.target i ≤ w.s.N i + period m :=
  (w.world.target_spec i).2

theorem before {x t : ℕ} (h : x ≤ w.world.target i)
    (g : i < t → 300*w.s.N i < x) : t ≤ i := by
  by_contra! f
  have := g f
  have := w.target_le i
  have := w.s.large i
  have := w.s.vu i
  have := w.s.un i
  omega

theorem ages_val (h : w.val d v ≤ w.world.target i) : d.1 ≤ i :=
  w.before h fun f => by have := w.val_late (d := d) f v; omega

theorem ages_tip (h : w.tip p ≤ w.world.target i) : p.1 < i := by
  have g := w.before (t := p.1) h fun f => by
    have z : 400*w.s.N i < w.tip p := w.point_late f (some none) p.2
    omega
  have := w.target_le i
  have := w.s.large i
  have := w.s.vu i
  have b := w.tip_band p
  rcases g.eq_or_lt with e|f
  · rw [e] at b; omega
  · exact f

theorem ages_link (hp : tipOK m p) (h : w.link p q v ≤ w.world.target i) :
    w.P.topAge p q ≤ i := w.before h (w.link_late hp q v)

theorem size (i x : ℕ) (h : w.heavy (w.P.active i) x) (b : x ≤ w.world.target i) :
    x ≤ 60*w.s.U i := by
  have := w.target_le i
  have := w.s.large i
  have := w.s.vu i
  rcases h with ⟨q,r,_,rfl⟩ | ⟨_,p,hp,rfl⟩ | ⟨_,p,q,v,hp,hq,_,rfl⟩
  · rcases (w.ages_val b).eq_or_lt with e|e
    · have z := w.val_band r.1 q.2
      rw [e] at z
      rcases z with g|⟨_,g,_⟩ <;> omega
    · have := w.s.earlier e
      have := w.val_bound r.1 q.2
      omega
  · have := w.s.earlier (w.ages_tip b)
    have := w.tip_bound p
    omega
  · rcases (w.ages_link hp b).eq_or_lt with e|e
    · have z := w.link_band hp hq v
      dsimp only at z
      rw [e] at z
      rcases z with g|⟨g,_⟩ <;> omega
    · have := w.s.earlier e
      have := w.link_bound hp hq v
      omega

theorem in_row {x : ℕ} (e : w.P.run i = some a) (h : w.heavy (w.P.active i) x)
    (b : x ≤ w.world.target i) (c : Candidate m (w.P.rad false) (wave (w.θ i) x)) :
    ∃ v ∈ a.2, x = w.row a.1 v := by
  have t := w.P.tpos
  rcases h with ⟨q,r,key,rfl⟩ | ⟨_,p,hp,rfl⟩ | ⟨key,p,q,v,hp,hq,hv,rfl⟩
  · obtain ⟨f,g⟩ := w.P.direct_hit e r.1 key c
      ((w.val_near (q := q) (w.ages_val b) r).mono (by linarith))
    exact ⟨_,g,by rw [f]; rfl⟩
  · obtain ⟨f,g⟩ := w.P.tip_hit (p := p) e c
      ((w.tip_near (w.ages_tip b).le hp).mono (by linarith))
    exact ⟨_,g,by rw [f]; rfl⟩
  · have age := w.ages_link hp b
    obtain ⟨f,g⟩ := w.P.merged_hit e key hq hp age c (w.link_near hp hq age hv)
    exact ⟨_,g,by rw [f]; rfl⟩

theorem meets {B : Set ℕ} (s : w.world.Seen B i) (e : w.P.run i = some a) :
    ∃ v ∈ a.2, w.row a.1 v ∈ B := by
  obtain ⟨x,b,h,k,c⟩ := s
  obtain ⟨v,g,rfl⟩ := w.in_row e h k c
  exact ⟨_,g,b⟩

theorem all_late {B : Set ℕ} {J : ℕ} (s : ∀ i ≥ J, w.world.Seen B i)
    (ok : w.P.allowed a) (h : J ≤ w.P.source a.1) :
    ∃ v ∈ a.2, w.row a.1 v ∈ B := by
  obtain ⟨i,e⟩ := w.P.scheduled ok
  have := (w.P.run_info e).2.1
  have := (w.P.source_le a.1).1
  exact w.meets (s _ (by omega)) e

end Site

end
end RichBasis.Rising
