import RichBasis.Scale

/-!
# Assembling the infinite set

An old integer is tested once. To decide membership at `x`, the only
recursive query has argument at most the old endpoint, strictly below `x`.
-/

namespace RichBasis

open Filter

structure Schedule (k : ℕ) (g : ℕ → ℕ) where
  b : ℕ → Block k
  test : ∀ i, (b i).s = 5+i
  next : ∀ i, (b (i+1)).P = (b i).Y
  ready : ∀ i, (b i).Ready g

namespace Schedule

variable {k : ℕ} {g : ℕ → ℕ}

theorem exists_schedule (hk : 1 ≤ k) (hg : Tendsto g atTop atTop) :
    Nonempty (Schedule k g) := by
  obtain ⟨b₀,hs,_,hr⟩ := Block.exists_ready hk (by decide : 5 ≤ 5) le_rfl hg
  have step (a : Block k) :
      ∃ b : Block k, b.s = a.s+1 ∧ b.P = a.Y ∧ b.Ready g := by
    have := a.hs; have := a.sp; have := a.py
    exact Block.exists_ready hk (by omega) (by omega) hg
  choose f hf using step
  let b : ℕ → Block k := Nat.rec b₀ (fun _ x => f x)
  have hstep (i : ℕ) : b (i+1) = f (b i) := rfl
  refine ⟨b,?_,?_,?_⟩
  · intro i
    induction i with
    | zero => exact hs
    | succ i ih =>
      rw [hstep, (hf (b i)).1, ih]
      omega
  · intro i; exact (hf (b i)).2.1
  · rintro (_|i)
    · exact hr
    · exact (hf (b i)).2.2

variable (u : Schedule k g)

theorem increasing : StrictMono (fun i => (u.b i).P) := by
  apply strictMono_nat_of_lt_succ
  intro i
  change (u.b i).P < (u.b (i+1)).P
  rw [u.next]
  exact (u.b i).py

theorem previous {i j : ℕ} (h : i < j) : (u.b i).Y ≤ (u.b j).P := by
  rw [← u.next]
  exact u.increasing.monotone h

def keep (x : ℕ) : Prop :=
  0 < x ∧ ∀ i, (u.b i).P < x → x ≤ (u.b i).Y →
    (u.b i).Allowed (keep (u.b i).s) x
termination_by x
decreasing_by have := (u.b i).sp; omega

def set : Set ℕ := {x | u.keep x}

theorem positive : 0 ∉ u.set := by
  intro h
  change u.keep 0 at h
  rw [keep] at h
  exact Nat.lt_irrefl _ h.1

theorem local_rule (i : ℕ) {x : ℕ} (hp : (u.b i).P < x) (hy : x ≤ (u.b i).Y) :
    x ∈ u.set ↔ (u.b i).Allowed ((u.b i).s ∈ u.set) x := by
  change u.keep x ↔ (u.b i).Allowed (u.keep (u.b i).s) x
  rw [keep]
  constructor
  · exact fun h => h.2 i hp hy
  · intro h
    refine ⟨by omega,?_⟩
    intro j hp' hy'
    rcases lt_trichotomy i j with hlt|rfl|hgt
    · have := u.previous hlt; omega
    · exact h
    · have := u.previous hgt; omega

theorem fits (i : ℕ) : (u.b i).Fits u.set := by
  refine ⟨fun hp hy => u.local_rule i hp hy, ?_⟩
  intro x hx hn
  have hp := u.next i
  have hm := (u.ready (i+1)).1
  rw [hp] at hm
  have hs := (u.b (i+1)).sp
  have hL := (u.b (i+1)).pL
  have hy := (u.b (i+1)).ly
  apply (u.local_rule (i+1) (by omega) (by omega)).mpr
  left
  rw [Nat.mod_eq_of_lt (by omega : x < (u.b (i+1)).M)]
  exact ⟨by omega, by omega, fun he => by omega⟩

theorem locate {r n : ℕ} (hn : C k * ((u.b r).P+1) < n) :
    ∃ i, r ≤ i ∧ C k * ((u.b i).P+1) ≤ n ∧ n ≤ C k * ((u.b i).Y+1) := by
  have hc := C_ge k
  have hex : ∃ i, n ≤ C k * ((u.b i).Y+1) := by
    refine ⟨n,?_⟩
    have := u.test n
    have := (u.b n).sp
    have := (u.b n).py
    have := Nat.le_mul_of_pos_left ((u.b n).Y+1) (by omega : 0 < C k)
    omega
  let i := Nat.find hex
  have hhi : n ≤ C k * ((u.b i).Y+1) := Nat.find_spec hex
  have hr : r ≤ i := by
    by_contra! h
    exact (not_le.mpr hn) (hhi.trans (Nat.mul_le_mul_left (C k) (Nat.succ_le_succ (u.previous h))))
  refine ⟨i,hr,?_,hhi⟩
  by_cases he : i = 0
  · have : i = r := by omega
    rw [this]
    exact hn.le
  · obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero he
    have hl : ¬ n ≤ C k * ((u.b j).Y+1) := Nat.find_min hex (by change j < i; omega)
    rw [hj,u.next]
    omega

end Schedule
end RichBasis
