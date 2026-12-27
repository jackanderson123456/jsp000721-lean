import RichBasis.Rising.Swaps

/-!
# The geometric data and common offsets
-/

namespace RichBasis.Rising

open Finset Filter Powers
open Wide hiding World Layout Plan Block
open Wide.Size
open scoped Classical
noncomputable section
variable {m : ℕ}

structure Design (m : ℕ) extends Wide.Size m where
  nets : toSize.Nets

namespace Design
variable (P : Design m)

def radius (_ : ℕ) := P.rad false
theorem radius_pos (i : ℕ) : 0 < P.radius i := P.rad_pos false
theorem radius_le (i : ℕ) : P.radius i ≤ 1/100 := P.rad_le false

end Design

/-- Data for the construction before imposing any test or counting hypotheses. -/
structure World (m : ℕ) where
  P : Design m
  s : Scales m
  θ : ℕ → ℝ
  key : ℕ → Key m
  key_high : ∀ i, High (key i)
  M : ℕ
  mp : 0 < M
  dense_at : ∀ i, Dense m M (θ i) (slit m (P.radius i))
  offset : ℕ → ℕ
  low : ∀ j, s.U j ≤ offset j
  up : ∀ j, offset j ≤ 2*s.U j
  cd : ∀ j, code m (offset j) = 0
  low_track : ∀ i {j}, j ≤ i → Near (turn m) (wave (θ i) (offset j)) 0 (1/20)
  Heavy : Key m → ℕ → Prop

namespace World
variable (w : World m)

theorem wide_dense (i : ℕ) : Dense m w.M (w.θ i) (slit m (wide m)) :=
  (w.dense_at i).mono (div_le_div_of_nonneg_right (w.P.rad_bounds false).2 (by positivity))

theorem inc : StrictMono w.offset := by
  intro i j h
  have := w.s.earlier h
  have := w.s.vu j
  have := w.s.un i
  have := w.up i
  have := w.low j
  omega

theorem offset_tag (x j : ℕ) : tag m (x+w.offset j) = tag m x := by
  rw [tag,stamp,code_add,w.cd,add_zero]
  rfl

theorem low_small {i j : ℕ} (u : Key m) (h : j < i) :
    0 < anchor u + w.offset j ∧ anchor u + w.offset j ≤ 2*w.s.V i := by
  obtain ⟨a,b,_⟩ := anchor_spec u
  have := w.s.earlier h
  have := w.s.large i
  have := w.s.un j
  have := w.up j
  omega

def target (i : ℕ) :=
  point (red m + post (w.key i) - m • post (padKey m)) (w.s.N i) 0

theorem target_spec (i : ℕ) :
    w.s.N i < w.target i ∧ w.target i ≤ w.s.N i + period m := point_first _ _

theorem target_tag (i : ℕ) :
    stamp m (m+1) (w.target i) = red m + post (w.key i) := by
  have e : tag m (w.target i) =
      red m + post (w.key i) - m • post (padKey m) := point_tag _ _ _
  rw [stamp,add_smul,add_comm (m • _),← add_assoc]
  change tag m (w.target i) + m • post (padKey m) = _
  rw [e,sub_add_cancel]

theorem target_large (i : ℕ) : i < w.target i := by
  have h : i ≤ w.s.U i := w.s.umono.id_le i
  have := w.s.un i
  have := w.target_spec i
  omega

end World

end
end RichBasis.Rising

/-!
# The summands and infinitely many low offsets
-/

namespace RichBasis.Rising

open Finset Filter Powers
open Wide hiding World Layout Plan Block
open Wide.Size
open scoped Classical
noncomputable section
variable {m : ℕ}

namespace World
variable (w : World m)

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

def layout : Layout m := ⟨w.offset,w.Heavy,w.Stripe,w.Zone⟩

abbrev A := w.layout.set

theorem low_mem {u : Key m} (hu : ¬High u) (k : ℕ) :
    anchor u + w.offset k ∈ w.A :=
  w.layout.put_low hu (w.low_small u (Nat.lt_succ_self k)).1
    ((w.offset_tag _ _).trans (anchor_spec u).2.2) (j := k) rfl

theorem least : ¬ Basis w.A m :=
  Layout.least w.P.hm (fun L =>
    ⟨_,(w.target_large L).le,_,w.key_high _,w.target_tag L⟩) _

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
end RichBasis.Rising

/-!
# Sums of the distinguished arms
-/

namespace RichBasis.Rising

open Finset Filter Powers
open Wide hiding World Layout Plan Block
open Wide.Size
open scoped Classical
noncomputable section
variable {m : ℕ}

namespace World
variable (w : World m)

variable {i x y : ℕ}

theorem confined {f : Fin m → ℕ} (st : ∀ j, w.Stripe j (f j))
    (lo : w.s.N i ≤ (∑ j, f j)+78*w.s.U i)
    (hi : (∑ j, f j) ≤ w.s.N i+9*w.s.U i) :
    ∀ j, w.Pattern i j (f j) := by
  have h := w.P.hm
  have u := w.s.upos i
  have or (j) :
      m*f j+100*(m*w.s.U i) ≤ w.s.N i ∨
      (m*f j ≤ w.s.N i+20*w.s.U i ∧ w.Pattern i j (f j)) := by
    have a : f j ≤ ∑ k, f k := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)
    rcases st j i with e|b|c
    · exact .inl e
    · omega
    · exact .inr c
  have top (j) : m*f j ≤ w.s.N i+20*w.s.U i := by rcases or j with l|r <;> omega
  intro j
  rcases or j with a|b
  · have t := sum_le_sum (s := univ.erase j) fun k _ => top k
    rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,smul_eq_mul] at t
    have e := sum_erase_add univ (fun k => m*f k) (mem_univ j)
    rw [← mul_sum univ] at e
    have eu : (m-1)*(w.s.N i+20*w.s.U i)+(w.s.N i+20*w.s.U i) =
        m*(w.s.N i+20*w.s.U i) := by rw [← Nat.succ_mul,show (m-1).succ=m by omega]
    have ml := Nat.mul_le_mul_left m lo
    have p := Nat.mul_pos (show 0 < m by omega) u
    rw [Nat.mul_add m, Nat.mul_left_comm m 20] at eu
    rw [Nat.mul_add m, Nat.mul_left_comm m 78] at ml
    omega
  · exact b.2

theorem radius_sum (i : ℕ) :
    ∑ j, w.radiusAt i j ≤ 11*w.P.radius i/10 := by
  have g : ∀ j, w.radiusAt i j ≤
      (if j = w.pivot then w.P.radius i else 0) + slit m (w.P.radius i) := by
    intro j
    unfold radiusAt
    split <;> linarith [slit_pos (w.P.radius_pos i) m]
  have h := sum_le_sum (s := univ) fun j _ => g j
  rw [sum_add_distrib,sum_ite_eq',if_pos (mem_univ _),sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul] at h
  linarith [slit_mul (w.P.radius_pos i).le m,w.P.radius_pos i]

theorem radius_nonneg (i : ℕ) (j : Fin m) : 0 ≤ w.radiusAt i j := by
  unfold radiusAt
  split
  · exact (w.P.radius_pos i).le
  · exact (slit_pos (w.P.radius_pos i) m).le

theorem radius_small (i : ℕ) (j : Fin m) : w.radiusAt i j ≤ 1 := by
  unfold radiusAt
  split <;> linarith [w.P.radius_le i,slit_le (w.P.radius_pos i).le m]

def Spectrum (m : ℕ) (r a : ℝ) : Prop :=
  ∃ z, Near (turn m) a z 0 ∧
    ((-(11*r/10) ≤ z ∧ z ≤ 11*r/10) ∨ (90*(m:ℝ) ≤ z ∧ z ≤ peak m + m))

theorem spectrum (h : w.layout.Red y)
    (lo : w.s.N i ≤ y+78*w.s.U i) (hi : y ≤ w.s.N i+9*w.s.U i) :
    Spectrum m (w.P.radius i) (w.phase i y) := by
  obtain ⟨f,rfl,hf⟩ := h
  have ha := w.confined hf lo hi
  have hm := real_m w.P.hm
  have hubm := hub_large w.P.hm
  have cut := w.P.radius_le i
  have sum := w.radius_sum i
  have q (j) : ∃ b, Near (turn m) (w.coord i j (f j)) b 0 ∧
      ((-w.radiusAt i j ≤ b ∧ b ≤ w.radiusAt i j) ∨ (hub m-1 ≤ b ∧ b ≤ hub m+1)) := by
    rcases ha j with r|r
    · obtain ⟨t,a,b,c⟩ := r.lift
      exact ⟨t,c,.inl ⟨by linarith,by linarith⟩⟩
    · obtain ⟨t,a,b,c⟩ := r.lift
      exact ⟨t,c,.inr ⟨a,b⟩⟩
  choose b hb ht using q
  refine ⟨∑ j, b j,?_,?_⟩
  · have e := Near.sum univ (f := fun j => w.coord i j (f j)) (g := b)
      (r := fun _ => (0:ℝ)) (fun j _ => hb j)
    rwa [w.sum_coord,sum_const_zero] at e
  by_cases small : ∀ j, -w.radiusAt i j ≤ b j ∧ b j ≤ w.radiusAt i j
  · left
    have u := sum_le_sum (s := univ) fun j _ => (small j).1
    have v := sum_le_sum (s := univ) fun j _ => (small j).2
    rw [sum_neg_distrib] at u
    constructor <;> linarith
  right
  obtain ⟨j,hj⟩ := not_forall.mp small
  have r := (ht j).resolve_left hj
  have l (k) : 0 ≤ b k + w.radiusAt i k := by
    rcases ht k with t|t <;> linarith [(w.radius_nonneg i k)]
  have a := single_le_sum (s := univ) (f := fun k => b k + w.radiusAt i k)
    (fun k _ => l k) (mem_univ j)
  rw [sum_add_distrib] at a
  have t : ∀ k, b k ≤ hub m+1 := by
    intro k; rcases ht k with g|g <;> linarith [w.radius_small i k]
  have u := sum_le_sum (s := univ) fun k _ => t k
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at u
  constructor
  · unfold hub at r; linarith [w.radius_nonneg i j]
  · unfold peak; linarith

theorem test_phase (h : w.layout.Red (w.target i-x)) (le : x ≤ 60*w.s.U i) :
    Candidate m (w.P.radius i) (wave (w.θ i) x) := by
  have := w.target_spec i
  have := w.s.large i
  have := w.s.vu i
  have := w.s.un i
  obtain ⟨z,t,a⟩ := w.spectrum (i := i) h (by omega) (by omega)
  rw [w.phase_sub i (by omega),phase,sub_self] at t
  have b := (Near.zero _).sub t
  rw [zero_sub,neg_sub,sub_zero,zero_sub,zero_add] at b
  rcases a with ⟨l,u⟩|⟨l,u⟩
  · exact .inl (b.move (by linarith) (by linarith))
  · exact .inr ⟨z,l,u,b⟩

end World

end
end RichBasis.Rising

/-!
# Reading the scales of a packet
-/

namespace RichBasis.Rising

open Finset Filter Powers
open Wide hiding World Layout Plan Block
open Wide.Size
open scoped Classical
noncomputable section
variable {m : ℕ}

namespace World
variable (w : World m)

variable {i x y : ℕ} {u : Key m} {l : Fin (m+1)}

theorem bias_bound (i : ℕ) (u : Key m) : w.bias i u ≤ w.s.G i := by
  unfold bias; split <;> omega

theorem zone_value (h : w.ZoneAt i u l x) :
    3*w.s.U i ≤ x ∧ x ≤ 2*w.s.N i := by
  have gb := w.bias_bound i u
  have a := Nat.mul_le_mul_left m gb
  have := w.s.deq i
  have := w.s.gd i
  have := w.s.dn i
  have := w.s.ug i
  have := w.s.vu i
  unfold ZoneAt at h
  split at h <;> omega

theorem zone_window (h : w.Zone (u,l) x)
    (hi : x ≤ w.s.U (i+1) + period m) : w.ZoneAt i u l x ∨ x ≤ w.s.V i := by
  obtain ⟨j,hj⟩ := h
  have a := w.zone_value hj
  rcases lt_trichotomy j i with p|rfl|p
  · have := w.s.earlier p
    exact .inr (by omega)
  · exact .inl hj
  · have hh : w.s.U (i+1) ≤ w.s.U j := w.s.umono.monotone p
    have := w.s.vu (i+1)
    have := w.s.large (i+1)
    omega

def rest (m : ℕ) := univ.erase (0 : Fin (m+1))

@[simp] theorem rest_size (m : ℕ) : #(rest m) = m := by simp [rest]

theorem rest_sum {α : Type} [AddCommMonoid α] (f : Fin (m+1) → α) :
    (∑ l ∈ rest m, f l) + f 0 = ∑ l, f l := sum_erase_add _ _ (mem_univ _)

theorem count_rest (f : Fin (m+1) → ℕ)
    (h : ∀ l, w.ZoneAt i u l (f l) ∨ f l ≤ w.s.V i) :
    ∃ k ≤ m, k*(w.s.D i+w.bias i u) ≤ ∑ l ∈ rest m, f l ∧
      (∑ l ∈ rest m, f l) ≤ k*(w.s.D i+w.bias i u) + m*w.s.V i ∧
      (k = m → ∀ l ∈ rest m, w.ZoneAt i u l (f l)) := by
  let C := (rest m).filter fun l => w.ZoneAt i u l (f l)
  let a := fun l => if w.ZoneAt i u l (f l) then w.s.D i+w.bias i u else 0
  have bounds (l) (hl : l ∈ rest m) : a l ≤ f l ∧ f l ≤ a l + w.s.V i := by
    have ne := (mem_erase.mp hl).1
    unfold a
    split
    · rename_i e
      rw [ZoneAt,if_neg ne] at e
      exact ⟨e.1,e.2.1⟩
    · rename_i n
      exact ⟨Nat.zero_le _,by rw [zero_add]; exact (h l).resolve_left n⟩
  have sub : C ⊆ rest m := filter_subset _ _
  have e : ∑ l ∈ rest m, a l = #C*(w.s.D i+w.bias i u) := by
    unfold a C
    rw [← sum_filter,sum_const,smul_eq_mul]
  have b := sum_le_sum fun l hl => (bounds l hl).1
  have t := sum_le_sum fun l hl => (bounds l hl).2
  rw [e] at b
  rw [sum_add_distrib,e,sum_const,smul_eq_mul,rest_size] at t
  refine ⟨#C,(card_le_card sub).trans (rest_size m).le,b,t,?_⟩
  intro he l hl
  have eq := eq_of_subset_of_card_le sub (by rw [rest_size,he])
  exact (mem_filter.mp (show l ∈ C by rwa [eq])).2

/-- The second entry is either zero or h, according as the pivot
comes from the past or from the current stage. -/
def Spot (i y b c p : ℕ) : Prop :=
  0 < c ∧ c ≤ m+1 ∧ (p = 0 ∨ p = m+1) ∧
  c*w.s.D i+c*b ≤ y+p*b+115*w.s.U i ∧
  y+p*b ≤ c*w.s.D i+c*b+16*w.s.U i

theorem spot (f : Fin (m+1) → ℕ)
    (h : ∀ l, w.Zone (u,l) (f l)) (e : ∑ l, f l = y + anchor u)
    (lo : w.s.U i ≤ 2*y) (hi : y ≤ w.s.U (i+1)) :
    ∃ c p, w.Spot i y (w.bias i u) c p ∧
      (c = m+1 → ∀ l, w.ZoneAt i u l (f l)) := by
  have a := anchor_spec u
  have r (l) : w.ZoneAt i u l (f l) ∨ f l ≤ w.s.V i := by
    have t : f l ≤ ∑ j, f j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ l)
    exact w.zone_window (h l) (by omega)
  obtain ⟨k,km,x,z,q⟩ := w.count_rest f r
  rw [Nat.mul_add] at x z
  have eq := (rest_sum f).trans e
  have := w.s.ueq i
  have := w.s.large i
  rcases r 0 with pivot|small
  · refine ⟨k+1,m+1,?_,?_⟩
    · rw [ZoneAt,if_pos rfl] at pivot
      refine ⟨by omega,by omega,.inr rfl,?_⟩
      simp only [Nat.add_mul,one_mul]
      constructor <;> omega
    · intro num l
      by_cases ne : l = 0
      · rwa [ne]
      exact q (by omega) l (mem_erase.mpr ⟨ne,mem_univ l⟩)
  · refine ⟨k,0,?_,fun a' => (by omega : False).elim⟩
    have non : 0 < k := by
      by_contra! e'
      rw [show k = 0 by omega,zero_mul,zero_mul] at z
      omega
    unfold Spot
    rw [zero_mul]
    omega

end World

end
end RichBasis.Rising

/-!
# Two simultaneous obstructions force a full packet
-/

namespace RichBasis.Rising

open Finset Filter Powers
open Wide hiding World Layout Plan Block
open Wide.Size
open scoped Classical
noncomputable section
variable {m : ℕ}

namespace World
variable (w : World m)

variable {i y c p e q : ℕ} {u : Key m}

private theorem equal_coeff {t x a b : ℕ} (h : x < t)
    (l : a*t ≤ b*t+x) (r : b*t ≤ a*t+x) : a = b := by
  rcases lt_trichotomy a b with t'|eq|t'
  · have h' := Nat.mul_le_mul_right t (show a+1 ≤ b from t')
    rw [Nat.succ_mul a] at h'; omega
  · exact eq
  · have h' := Nat.mul_le_mul_right t (show b+1 ≤ a from t')
    rw [Nat.succ_mul b] at h'; omega

theorem match_spots (A : w.Spot i y 0 c p) (B : w.Spot i y (w.s.G i) e q) :
    c = m+1 ∧ w.s.N i ≤ y + 115*w.s.U i ∧ y ≤ w.s.N i+16*w.s.U i := by
  obtain ⟨pc,_,_,a,b⟩ := A
  simp only [mul_zero,add_zero] at a b
  obtain ⟨_,em,qm,r,t⟩ := B
  have h1 := Nat.mul_le_mul_right (w.s.G i) em
  have h2 := Nat.mul_le_mul_right (w.s.G i) (show q ≤ m+1 by omega)
  have u := w.s.upos i
  have ug := w.s.ug i
  have g := w.s.deq i
  have bound : (m+1)*w.s.G i+131*w.s.U i < w.s.D i := by
    rw [Nat.add_mul,one_mul]; omega
  have same : c = e := equal_coeff bound (by omega) (by omega)
  subst e
  have qeq : c = q := equal_coeff (show 131*w.s.U i < w.s.G i by omega)
    (by omega) (by omega)
  have he : c = m+1 := by omega
  rw [he] at a b
  exact ⟨he,a,b⟩

theorem sum_wave (i : ℕ) (f : Fin (m+1) → ℕ)
    (h : ∀ l ∈ rest m, Near (turn m) (wave (w.θ i) (f l)) 0 (slit m 1)) :
    Near (turn m) (wave (w.θ i) (∑ l ∈ rest m, f l)) 0 (1/100) := by
  have e := Near.sum_const (rest m) (f := fun l => wave (w.θ i) (f l)) 0 (slit m 1) h
  rw [rest_size,mul_zero,← wave_sum] at e
  exact e.mono (slit_mul (by norm_num) _)

theorem zone_phase (f : Fin (m+1) → ℕ) (h : ∀ l, w.ZoneAt i u l (f l))
    (e : ∑ l, f l = y + anchor u) :
    ¬ Near (turn m) (w.phase i y) (peak m) (3/20) := by
  intro a
  have free (l) (hl : l ∈ rest m) : Near (turn m) (wave (w.θ i) (f l)) 0 (slit m 1) := by
    have t := h l
    rw [ZoneAt,if_neg (mem_erase.mp hl).1] at t
    exact t.2.2
  have s := w.sum_wave i f free
  have t := h 0
  rw [ZoneAt,if_pos rfl] at t
  have g := congrArg (wave (w.θ i)) ((rest_sum f).trans e)
  rw [wave_add,wave_add] at g
  apply t.2.2
  have eq : w.phase i (f 0) - wave (w.θ i) (anchor u) =
      w.phase i y - wave (w.θ i) (∑ l ∈ rest m, f l) := by unfold phase; linarith
  rw [eq]
  have c := a.sub s
  rw [sub_zero] at c
  exact c.mono (by norm_num)

theorem sealed_loc (hs : w.layout.Sealed y)
    (lo : w.s.U i ≤ 2*y) (hi : y ≤ w.s.U (i+1)) :
    w.s.N i ≤ y+115*w.s.U i ∧ y ≤ w.s.N i+16*w.s.U i ∧
    ¬Near (turn m) (w.phase i y) (peak m) (3/20) := by
  obtain ⟨u,a,f,h,e⟩ := hs false
  obtain ⟨v,b,f',h',e'⟩ := hs true
  obtain ⟨c,p,x,full⟩ := w.spot f h e lo hi
  obtain ⟨d,q,z,_⟩ := w.spot f' h' e' lo hi
  simp only [bias,a,Bool.false_eq_true,if_false] at x
  simp only [bias,b,if_true] at z
  obtain ⟨eq,l,r⟩ := w.match_spots x z
  exact ⟨l,r,w.zone_phase f (full eq) e⟩

end World

end
end RichBasis.Rising
