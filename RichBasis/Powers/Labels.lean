import RichBasis.Powers.Palette

/-!
# Anchors, packets and arms

An anchor has all the bits of its own packet. A band has just
one bit. The bands of a packet add to the anchor plus a fixed
core. An arm can use arbitrary bits on its axis, and no others.
-/

namespace RichBasis.Powers

open Finset
noncomputable section
variable {m : ℕ}

abbrev Special (m : ℕ) := Key m ⊕ Bit m
abbrev Row (m : ℕ) := Fin m ⊕ Special m

def pinKey (m : ℕ) : Key m := ((1,3),fun _ => 1)
def padKey (m : ℕ) : Key m := ((0,0),fun _ => 0)

def guard (c : Fin m → Color m) (r : Fin (m+1)) : Key m :=
  (((r.val+2:ℕ),1),c)

theorem guard_inj (c : Fin m → Color m) : Function.Injective (guard c) := by
  intro i l e
  have h := congrArg (fun u : Key m => u.1.1) e
  change ((i.val+2:ℕ) : ZMod (4*m+8)) = ((l.val+2:ℕ) : ZMod (4*m+8)) at h
  apply Fin.ext
  have t := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at t
  omega

theorem guard_first (c : Fin m → Color m) (r : Fin (m+1)) :
    (guard c r).1.1 ≠ 0 ∧ (guard c r).1.1 ≠ 1 := by
  have h : (guard c r).1.1.val = r.val+2 := ZMod.val_natCast_of_lt (by omega)
  constructor
  · intro e
    rw [e,ZMod.val_zero] at h
    omega
  · intro e
    rw [e,ZMod.val_one'' (by omega)] at h
    omega

theorem guard_ne_pin (c : Fin m → Color m) (r : Fin (m+1)) :
    guard c r ≠ pinKey m := fun e => (guard_first c r).2 (congrArg (fun u : Key m => u.1.1) e)

theorem guard_ne_pad (c : Fin m → Color m) (r : Fin (m+1)) :
    guard c r ≠ padKey m := fun e => (guard_first c r).1 (congrArg (fun u : Key m => u.1.1) e)

private theorem nz {n : ℕ} (h : 1 < n) : (1 : ZMod n) ≠ 0 := by
  haveI : Fact (1 < n) := ⟨h⟩
  exact one_ne_zero

theorem pin_ne_pad (m : ℕ) : pinKey m ≠ padKey m := by
  intro e
  exact nz (n := 4*m+8) (by omega) (congrArg (fun u : Key m => u.1.1) e)

def Alone (u : Key m) : Prop := u.1.1 ≠ 0 ∧ u.1.2 ≠ 0

theorem alone_pin (m : ℕ) : Alone (pinKey m) := by
  refine ⟨nz (by omega),?_⟩
  have h : (pinKey m).1.2.val = 3 :=
    ZMod.val_natCast_of_lt (n := 4*m+9) (a := 3) (by omega)
  intro e
  rw [e,ZMod.val_zero] at h
  omega

theorem alone_guard (c : Fin m → Color m) (r : Fin (m+1)) :
    Alone (guard c r) := ⟨(guard_first c r).1,nz (by omega)⟩

def grid : Special m → Key m
  | .inl u => u
  | .inr (u,l) =>
    ((if l = 0 then u.1.1 else 0, if l.val = 1 then u.1.2 else 0),
      fun j => if l = 0 then u.2 j else 0)

theorem get_anchor {s : Special m} {u : Key m} (hu : Alone u) (e : grid s = u) :
    s = .inl u := by
  subst u
  rcases s with u|⟨u,l⟩
  · rfl
  · by_cases h : l = 0
    · subst l
      exact (hu.2 (by simp [grid])).elim
    · exact (hu.1 (by simp [grid,h])).elim

def hasBit (b : Bit m) : Row m → Prop
  | .inl _ => False
  | .inr (.inl u) => b.1 = u
  | .inr (.inr d) => b = d

open scoped Classical in
def flag (b : Bit m) (w : Row m) : ℕ := if hasBit b w then 1 else 0

theorem flag_one {b : Bit m} {w : Row m} : flag b w = 1 ↔ hasBit b w := by
  classical
  simp [flag]

theorem flag_zero {b : Bit m} {w : Row m} : flag b w = 0 ↔ ¬ hasBit b w := by
  classical
  simp [flag]

def label (s : Special m) : Label m :=
  ((grid s).1,fun j => tip j ((grid s).2 j),fun _ b => (flag b (.inr s) : ℕ))

def post (u : Key m) := label (.inl u)
def strip (b : Bit m) := label (.inr b)

def red (m : ℕ) : Label m := (0,rho,0)

def Core (z : Label m) : Prop := z.1 = 0 ∧ ∀ j, z.2.1 j ∈ palette j

theorem core_red (m : ℕ) : Core (red m) := ⟨rfl,rho_mem⟩

theorem post_same (u : Key m) (j : Fin m) (l : Fin (m+1)) :
    (post u).2.2 j (u,l) = 1 := by
  change ((flag (u,l) (.inr (.inl u)) : ℕ) : ZMod _) = 1
  rw [flag_one.mpr (show hasBit (u,l) (.inr (.inl u)) from rfl), Nat.cast_one]

theorem post_other {u v : Key m} (h : v ≠ u) (j : Fin m) (l : Fin (m+1)) :
    (post u).2.2 j (v,l) = 0 := by
  change ((flag (v,l) (.inr (.inl u)) : ℕ) : ZMod _) = 0
  rw [flag_zero.mpr (show ¬ hasBit (v,l) (.inr (.inl u)) from h), Nat.cast_zero]

theorem strip_entry (u : Key m) (l : Fin (m+1)) (j : Fin m) (b : Bit m) :
    (strip (u,l)).2.2 j b = if b = (u,l) then 1 else 0 := by
  classical
  change ((flag b (.inr (.inr (u,l))) : ℕ) : ZMod _) = _
  split
  · rename_i h
    rw [flag_one.mpr (show hasBit b (.inr (.inr (u,l))) from h), Nat.cast_one]
  · rename_i h
    rw [flag_zero.mpr (show ¬hasBit b (.inr (.inr (u,l))) from h), Nat.cast_zero]

theorem strip_inj (hm : 2 ≤ m) : Function.Injective (strip (m := m)) := by
  rintro ⟨u,l⟩ ⟨v,k⟩ e
  by_contra h
  let j : Fin m := ⟨0,by omega⟩
  have t := congrFun (congrFun (congrArg (fun z : Label m => z.2.2) e) j) (u,l)
  rw [strip_entry,strip_entry,if_pos rfl,if_neg h] at t
  exact (show (1:ℕ) ≠ 0 by decide) (read_eq (i := (j,.inr (u,l))) (by omega) (by omega)
    (by rw [Nat.cast_one,Nat.cast_zero]; exact t))

theorem packet_sum (hm : 2 ≤ m) (u : Key m) :
    ∑ l : Fin (m+1), strip (u,l) = red m + post u := by
  classical
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (funext fun j => ?_)
    (funext fun j => funext fun b => ?_))
  · simp [Prod.fst_sum,strip,post,label,grid,red]
  · let one : Fin (m+1) := ⟨1,by omega⟩
    have eq (l : Fin (m+1)) : l.val = 1 ↔ l = one := by
      exact ⟨fun e => Fin.ext e, fun e => by rw [e]⟩
    simp [Prod.fst_sum,Prod.snd_sum,strip,post,label,grid,red,eq]
  · simp only [Prod.snd_sum,Prod.fst_sum,Finset.sum_apply]
    rw [← add_sum_erase _ _ (mem_univ (0 : Fin (m+1)))]
    have e : ∑ l ∈ (univ.erase (0 : Fin (m+1))), (strip (u,l)).2.1 j = rho j := by
      rw [sum_congr rfl (g := fun _ => tip j 0)
        (fun l hl => by simp [strip,label,grid,(mem_erase.mp hl).1])]
      rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
      simp [rho]
    rw [e,add_comm]
    simp [red,strip,label,grid,post]
  · rcases b with ⟨v,k⟩
    simp only [Prod.snd_sum,Finset.sum_apply,strip_entry]
    change (∑ l : Fin (m+1), if (v,k) = (u,l) then (1:ZMod _) else 0) =
      0 + (post u).2.2 j (v,k)
    by_cases h : v = u
    · subst v
      simp [post_same]
    · simp [Prod.mk.injEq,h,post_other h]


def Arm (j : Fin m) (z : Label m) : Prop :=
  z.1 = 0 ∧ z.2.1 j ∈ palette j ∧
  ∀ i, i ≠ j → z.2.1 i = 0 ∧ z.2.2 i = 0

def axis (z : Label m) (j : Fin m) : Label m :=
  (0, Pi.single j (z.2.1 j), Pi.single j (z.2.2 j))

theorem axis_arm {z : Label m} (hz : Core z) (j : Fin m) : Arm j (axis z j) := by
  refine ⟨rfl,by simpa [axis] using hz.2 j,fun i hi => ?_⟩
  simp [axis,Pi.single_eq_of_ne hi]

theorem sum_axes {z : Label m} (hz : Core z) : ∑ j, axis z j = z := by
  refine Prod.ext ?_ (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
  · rw [Prod.fst_sum,hz.1]
    exact sum_eq_zero (fun _ _ => rfl)
  · rw [Prod.snd_sum,Prod.fst_sum,Finset.sum_apply,sum_eq_single j]
    · simp [axis]
    · intro i _ hi
      exact Pi.single_eq_of_ne hi.symm _
    · simp
  · rw [Prod.snd_sum,Prod.snd_sum,Finset.sum_apply,sum_eq_single j]
    · simp [axis]
    · intro i _ hi
      exact Pi.single_eq_of_ne hi.symm _
    · simp

theorem arm_unique {z : Label m} {i j : Fin m} (h : Arm i z) (k : Arm j z) : i = j :=
  by_contra fun e => palette_ne_zero h.2.1 (k.2.2 _ e).1

theorem axis_inj {z : Label m} (hz : Core z) : Function.Injective (axis z) := by
  intro i j e
  exact arm_unique (e ▸ axis_arm hz i : Arm i (axis z j)) (axis_arm hz j)

theorem arm_not_special (hm : 2 ≤ m) {j : Fin m} {z : Label m} (a : Arm j z)
    (s : Special m) : z ≠ label s := by
  intro e
  subst z
  have h : #{j} < #(univ : Finset (Fin m)) := by
    rw [card_singleton,card_univ,Fintype.card_fin]; omega
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card h
  have he := (a.2.2 i (by simpa using hi)).1
  let c := (grid s).2 i
  have ht : tip i c c = 0 := congrFun he c
  rw [tip_self] at ht
  exact (show (1:ℕ) ≠ 0 by decide) (read_eq (i := (i,.inl c)) (by omega) (by omega)
    (by rw [Nat.cast_one,Nat.cast_zero]; exact ht))

def Allowed : Special m → Prop
  | .inl _ => True
  | .inr b => b.1 ≠ pinKey m

def Shape (w : Row m) (z : Label m) : Prop :=
  match w with
  | .inl j => Arm j z
  | .inr s => Allowed s ∧ z = label s

abbrev needle (m : ℕ) : Row m := .inr (.inl (pinKey m))

theorem hasPinBit {w : Row m} {z : Label m} (a : Shape w z) (l : Fin (m+1)) :
    hasBit (pinKey m,l) w ↔ w = needle m := by
  rcases w with j|u|b
  · simp [hasBit,needle]
  · simp [hasBit,needle,eq_comm]
  · have h : b.1 ≠ pinKey m := a.1
    have ne : (pinKey m,l) ≠ b := by
      intro e
      exact h (congrArg Prod.fst e.symm)
    simp [hasBit,needle,ne]

end
end RichBasis.Powers
