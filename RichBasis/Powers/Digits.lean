import RichBasis.Basis
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Abel

/-!
# The finite group of labels

Write `m = h - 1`. The first two coordinates are markers. There
are `m` axes, each with a palette of coarse coordinates and a
second collection of coordinates for counting packet members.
All coordinate moduli are pairwise coprime. This lets us prescribe
one label by a single ordinary arithmetic progression.
-/

namespace RichBasis.Powers

open Finset
noncomputable section
variable {m : ℕ}

abbrev Color (m : ℕ) := Fin (m+4)
abbrev Marker (m : ℕ) := ZMod (4*m+8) × ZMod (4*m+9)
abbrev Key (m : ℕ) := Marker m × (Fin m → Color m)
abbrev Bit (m : ℕ) := Key m × Fin (m+1)
abbrev Cell (m : ℕ) := Fin m × (Color m ⊕ Bit m)
abbrev Site (m : ℕ) := Bool ⊕ Cell m

private def nextPrime (n : ℕ) : ℕ := (Nat.exists_infinite_primes n).choose

private theorem nextPrime_spec (n : ℕ) :
    n ≤ nextPrime n ∧ (nextPrime n).Prime :=
  (Nat.exists_infinite_primes n).choose_spec

private def seqPrime : ℕ → ℕ
  | 0 => nextPrime 2
  | n+1 => nextPrime (seqPrime n+1)

private theorem seqPrime_prime (n : ℕ) : (seqPrime n).Prime := by
  cases n with
  | zero => exact (nextPrime_spec 2).2
  | succ n => exact (nextPrime_spec (seqPrime n+1)).2

private theorem seqPrime_mono : StrictMono seqPrime :=
  strictMono_nat_of_lt_succ fun n => (nextPrime_spec (seqPrime n+1)).1

/-- A separate large prime for each digit. -/
def prime (a : Cell m) : ℕ :=
  seqPrime (4*m + 11 + (Fintype.equivFin (Cell m) a).val)

theorem prime_prime (a : Cell m) : (prime a).Prime := seqPrime_prime _

theorem prime_large (a : Cell m) : 4*m+10 < prime a := by
  unfold prime
  exact lt_of_lt_of_le (by simp only [id_eq]; omega) (seqPrime_mono.id_le _)

instance (a : Cell m) : NeZero (prime a) := ⟨(prime_prime a).ne_zero⟩

theorem prime_inj : Function.Injective (prime (m := m)) := by
  intro a b e
  have h := seqPrime_mono.injective e
  exact (Fintype.equivFin _).injective (Fin.ext (Nat.add_left_cancel h))

abbrev Coarse (j : Fin m) := (c : Color m) → ZMod (prime (j, .inl c))
abbrev Phase (j : Fin m) := (b : Bit m) → ZMod (prime (j, .inr b))
abbrev Label (m : ℕ) :=
  Marker m × ((j : Fin m) → Coarse j) × ((j : Fin m) → Phase j)

def modulus : Site m → ℕ
  | .inl false => 4*m+8
  | .inl true => 4*m+9
  | .inr a => prime a

theorem modulus_pos (s : Site m) : 0 < modulus s := by
  rcases s with ((_|_)|a)
  · change 0 < 4*m+8
    omega
  · change 0 < 4*m+9
    omega
  · exact (prime_prime a).pos

instance (s : Site m) : NeZero (modulus s) := ⟨(modulus_pos s).ne'⟩

def coord (z : Label m) : (s : Site m) → ZMod (modulus s)
  | .inl false => z.1.1
  | .inl true => z.1.2
  | .inr (j, .inl c) => z.2.1 j c
  | .inr (j, .inr b) => z.2.2 j b

theorem label_ext {x y : Label m} (e : ∀ i, coord x i = coord y i) : x = y := by
  refine Prod.ext (Prod.ext (e (.inl false)) (e (.inl true))) (Prod.ext ?_ ?_)
  · exact funext fun j => funext fun c => e (.inr (j,.inl c))
  · exact funext fun j => funext fun b => e (.inr (j,.inr b))

def code (m n : ℕ) : Label m := ((n,n),fun _ _ => n,fun _ _ => n)

theorem code_coord (n : ℕ) (s : Site m) : coord (code m n) s = n := by
  rcases s with ((_|_)|⟨j,c|b⟩) <;> rfl

@[simp] theorem code_zero (m : ℕ) : code m 0 = 0 := by
  simp [code]
  exact ⟨rfl,rfl⟩

theorem code_add (m a b : ℕ) : code m (a+b) = code m a + code m b := by
  simp [code,Prod.mk_add_mk, Pi.add_def]

def period (m : ℕ) := ∏ i : Site m, modulus i

theorem period_pos (m : ℕ) : 0 < period m :=
  Nat.pos_of_ne_zero <| prod_ne_zero_iff.mpr fun i _ => (modulus_pos i).ne'


theorem code_period (m : ℕ) : code m (period m) = 0 := by
  apply label_ext
  intro s
  rw [code_coord]
  have z : coord (0 : Label m) s = 0 := by
    rw [← code_zero,code_coord,Nat.cast_zero]
  rw [z, ZMod.natCast_eq_zero_iff]
  exact dvd_prod_of_mem _ (mem_univ _)

theorem code_mul_period (m n : ℕ) : code m (period m*n) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,code_add,code_period,ih,add_zero]

theorem code_mod (m n : ℕ) : code m (n % period m) = code m n := by
  conv_rhs => rw [← Nat.mod_add_div n (period m), code_add, code_mul_period, add_zero]

private theorem separated (i : Bool) (a : Cell m) :
    (modulus (.inl i : Site m)).Coprime (prime a) := by
  apply Nat.Coprime.symm
  apply (prime_prime a).coprime_iff_not_dvd.mpr
  exact Nat.not_dvd_of_pos_of_lt (modulus_pos _)
    (by cases i <;> simp [modulus] <;> have := prime_large a <;> omega)

theorem coprime {s t : Site m} (h : s ≠ t) : (modulus s).Coprime (modulus t) := by
  have near : (4*m+8).Coprime (4*m+9) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  rcases s with i|a <;> rcases t with j|b
  · cases i <;> cases j
    · contradiction
    · exact near
    · exact near.symm
    · contradiction
  · exact separated i b
  · exact (separated j a).symm
  · exact (Nat.coprime_primes (prime_prime a) (prime_prime b)).2 fun e =>
      h (congrArg _ (prime_inj e))

theorem code_onto (z : Label m) : ∃ n, code m n = z := by
  let r := Nat.chineseRemainderOfFinset (fun s => (coord z s).val) modulus univ
    (fun i _ => (modulus_pos i).ne') (fun _ _ _ _ h => coprime h)
  refine ⟨r.val, label_ext fun i => ?_⟩
  rw [code_coord]
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).2
    (r.property i (mem_univ _))).trans (ZMod.natCast_zmod_val _)

theorem small_lift (z : Label m) : ∃ n, 0 < n ∧ n ≤ period m ∧ code m n = z := by
  obtain ⟨n,rfl⟩ := code_onto z
  have h := Nat.mod_lt n (period_pos m)
  by_cases e : n % period m = 0
  · exact ⟨period m,period_pos _,le_rfl, by rw [code_period,← code_mod m n,e,code_zero]⟩
  · exact ⟨n % period m,Nat.pos_of_ne_zero e,h.le,code_mod _ _⟩

end
end RichBasis.Powers
