import RichBasis.Powers.Labels

/-!
# Reading the digits on a missing axis

If an axis is omitted, the phase digits are small nonnegative
counts of the bits contributed by the special terms. In a core
of length m even the coarse digits then force all terms to be
special and all their colours to be zero.
-/

namespace RichBasis.Powers

open Finset
noncomputable section
variable {m : ℕ}
variable {ι : Type} {I : Finset ι} {w : ι → Row m} {z : ι → Label m}

def Fits (I : Finset ι) (w : ι → Row m) (z : ι → Label m) : Prop :=
  ∀ i ∈ I, Shape (w i) (z i)

def Missing (I : Finset ι) (w : ι → Row m) (j : Fin m) : Prop :=
  ∀ i ∈ I, w i ≠ .inl j

def Full (I : Finset ι) (w : ι → Row m) : Prop :=
  ∀ j : Fin m, ∃ i ∈ I, w i = .inl j

def IsSpecial : Row m → Prop
  | .inl _ => False
  | .inr _ => True

def index : Row m → Key m
  | .inl _ => padKey m
  | .inr s => grid s

theorem not_full (h : ¬ Full I w) : ∃ j, Missing I w j := by
  unfold Full at h
  push Not at h
  exact h

theorem Shape.tone {j : Fin m} {u : Row m} {x : Label m}
    (a : Shape u x) (e : u ≠ .inl j) (b : Bit m) :
    x.2.2 j b = (flag b u : ℕ) := by
  rcases u with i|s
  · have h : j ≠ i := fun he => e (congrArg Sum.inl he.symm)
    have t := (a.2.2 j h).2
    rw [t,Pi.zero_apply,flag_zero.mpr (by simp [hasBit]),Nat.cast_zero]
  · rw [a.2]
    rfl

open scoped Classical in
def tally (I : Finset ι) (w : ι → Row m) (b : Bit m) :=
  #(I.filter fun i => hasBit b (w i))

theorem tally_le (I : Finset ι) (w : ι → Row m) (b : Bit m) : tally I w b ≤ #I :=
  by classical exact card_filter_le _ _

theorem tally_pos {b : Bit m} : 0 < tally I w b ↔ ∃ i ∈ I, hasBit b (w i) := by
  classical
  simp [tally,card_pos,Finset.Nonempty]

theorem missing_tally {j : Fin m} (a : Fits I w z) (e : Missing I w j) (b : Bit m) :
    (∑ i ∈ I, z i).2.2 j b = (tally I w b : ℕ) := by
  classical
  rw [Prod.snd_sum,Prod.snd_sum,sum_apply,sum_apply]
  rw [sum_congr rfl (fun i hi => (a i hi).tone (e i hi) b)]
  simp [flag,tally]

open scoped Classical in
theorem missing_coarse {j : Fin m} (a : Fits I w z) (e : Missing I w j) :
    (∑ i ∈ I, z i).2.1 j = ∑ i ∈ I.filter (fun i => IsSpecial (w i)),
      tip j ((index (w i)).2 j) := by
  classical
  rw [Prod.snd_sum,Prod.fst_sum,sum_apply,sum_filter]
  apply sum_congr rfl
  intro i hi
  have f := a i hi
  have g := e i hi
  rcases h : w i with k|s
  · rw [h] at f g
    have t : j ≠ k := fun he => g (congrArg Sum.inl he.symm)
    rw [(f.2.2 j t).1,if_neg (by simp [IsSpecial])]
  · rw [h] at f
    rw [f.2,if_pos (by simp [IsSpecial])]
    rfl


theorem missing_all {j : Fin m} (a : Fits I w z) (e : Missing I w j)
    (k : #I = m) (c : Core (∑ i ∈ I, z i)) :
    ∀ i ∈ I, IsSpecial (w i) ∧ (index (w i)).2 j = 0 := by
  classical
  have h := c.2 j
  rw [missing_coarse a e] at h
  have b : #(I.filter (fun i => IsSpecial (w i))) ≤ m+1 :=
    (card_filter_le _ _).trans (by omega)
  have q := (palette_short b h).2
  rw [filter_filter] at q
  have all := card_filter_eq_iff.mp (q.trans k.symm)
  exact fun i hi => ⟨(all i hi).1,(all i hi).2.symm⟩

theorem special_missing (h : ∀ i ∈ I, IsSpecial (w i)) (j : Fin m) : Missing I w j := by
  intro i hi e
  have := h i hi
  rw [e] at this
  exact this

theorem pin_color (m : ℕ) (j : Fin m) : (index (needle m)).2 j ≠ 0 := by
  change (1 : Fin (m+4)) ≠ 0
  intro e
  have h := congrArg Fin.val e
  simp at h

theorem no_pin_of_missing {j : Fin m} (a : Fits I w z) (e : Missing I w j)
    (k : #I = m) (c : Core (∑ i ∈ I, z i)) :
    ∀ i ∈ I, w i ≠ needle m := by
  intro i hi he
  have h := (missing_all a e k c i hi).2
  rw [he] at h
  exact pin_color _ _ h

/-- An exceptional core for which the full representation
containing a non-pin special term cannot use a pin. -/
def Clean (z : Label m) : Prop :=
  (∀ j, z.2.1 j = rho j) ∧ ∀ j, z.2.2 j (pinKey m,0) = 0

theorem clean_red (m : ℕ) : Clean (red m) := ⟨fun _ => rfl,fun _ => rfl⟩

theorem clean_of_missing {j : Fin m} (a : Fits I w z) (e : Missing I w j)
    (k : #I = m) (c : Core (∑ i ∈ I, z i)) :
    Clean (∑ i ∈ I, z i) := by
  classical
  have all : ∀ i ∈ I, IsSpecial (w i) := fun i hi => (missing_all a e k c i hi).1
  have miss := special_missing all
  constructor
  · intro l
    have h := c.2 l
    rw [missing_coarse a (miss l)] at h ⊢
    exact (palette_short ((card_filter_le _ _).trans (by omega)) h).1
  · intro l
    rw [missing_tally a (miss l)]
    have ht : tally I w (pinKey m,0) = 0 := by
      by_contra! h
      obtain ⟨i,hi,hb⟩ := tally_pos.mp (Nat.pos_of_ne_zero h)
      exact no_pin_of_missing a e k c i hi ((hasPinBit (a i hi) 0).mp hb)
    rw [ht,Nat.cast_zero]

theorem has_no_bits {j : Fin m} (a : Fits I w z) (e : Missing I w j)
    (k : #I ≤ m+1) (hz : (∑ i ∈ I, z i).2.2 j = 0) :
    ∀ i ∈ I, ¬ IsSpecial (w i) := by
  intro i hi hs
  have exists_bit : ∃ b, hasBit b (w i) := by
    rcases h : w i with l|u|b
    · rw [h] at hs
      exact hs.elim
    · exact ⟨(u,0),rfl⟩
    · exact ⟨b,rfl⟩
  obtain ⟨b,hb⟩ := exists_bit
  have eq := missing_tally a e b
  rw [hz,Pi.zero_apply] at eq
  have u := tally_pos.mpr (show ∃ i ∈ I, hasBit b (w i) from ⟨i,hi,hb⟩)
  have t : tally I w b = 0 :=
    read_eq (i := (j,.inr b)) ((tally_le _ _ _).trans (by omega)) (by omega)
      (by rw [Nat.cast_zero]; exact eq.symm)
  omega


theorem no_bit_of_zero {j : Fin m} (a : Fits I w z) (e : Missing I w j)
    (k : #I ≤ m+1) (b : Bit m) (hz : (∑ i ∈ I, z i).2.2 j b = 0) :
    ∀ i ∈ I, ¬ hasBit b (w i) := by
  intro i hi hb
  have eq := missing_tally a e b
  rw [hz] at eq
  have u := tally_pos.mpr (show ∃ i ∈ I, hasBit b (w i) from ⟨i,hi,hb⟩)
  have t : tally I w b = 0 :=
    read_eq (i := (j,.inr b)) ((tally_le _ _ _).trans (by omega)) (by omega)
      (by rw [Nat.cast_zero]; exact eq.symm)
  omega

theorem red_full (hm : 2 ≤ m) (a : Fits I w z) (k : #I = m)
    (h : ∑ i ∈ I, z i = red m) : Full I w := by
  by_contra e
  obtain ⟨j,hj⟩ := not_full e
  have c : Core (∑ i ∈ I, z i) := h ▸ core_red m
  have hp := has_no_bits a hj (by omega) (by rw [h]; rfl)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #I by omega)
  exact hp i hi (missing_all a hj k c i hi).1

def Packet (I : Finset ι) (w : ι → Row m) (u : Key m) : Prop :=
  ∀ l : Fin (m+1), ∃ i ∈ I, w i = .inr (.inr (u,l))

theorem get_all_strips {u : Key m} (h : ∀ i ∈ I, w i ≠ .inr (.inl u))
    (e : ∀ l, 0 < tally I w (u,l)) : Packet I w u := by
  intro l
  obtain ⟨i,hi,hb⟩ := tally_pos.mp (e l)
  refine ⟨i,hi,?_⟩
  rcases hw : w i with j|v|b <;> rw [hw] at hb
  · exact hb.elim
  · exact (h i hi (hw.trans (by rw [show u = v from hb]))).elim
  · exact congrArg (fun x : Bit m => (Sum.inr (Sum.inr x) : Row m)) (Eq.symm hb)

theorem packet_exhausts [DecidableEq ι] {u : Key m} (h : Packet I w u) (k : #I = m+1) :
    ∃ f : Fin (m+1) → ι, Function.Injective f ∧ univ.image f = I ∧
      ∀ l, w (f l) = .inr (.inr (u,l)) := by
  choose f hf hw using h
  have inj : Function.Injective f := by
    intro i l e
    have t := congrArg w e
    rw [hw,hw] at t
    simpa using t
  refine ⟨f,inj,eq_of_subset_of_card_le ?_ ?_,hw⟩
  · exact image_subset_iff.mpr fun l _ => hf l
  · rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin,k]

theorem packet_result (hm : 2 ≤ m) {u : Key m} (h : Packet I w u)
    (a : Fits I w z) (k : #I = m+1) : ∑ i ∈ I, z i = red m + post u := by
  classical
  obtain ⟨f,inj,e,hf⟩ := packet_exhausts h k
  rw [← e,sum_image inj.injOn,← packet_sum hm]
  apply sum_congr rfl
  intro l _
  have hi := a (f l) (by rw [← e]; exact mem_image_of_mem f (mem_univ _))
  rw [hf] at hi
  exact hi.2

/-- Two different failed translations cannot share a missing axis
unless the first representation consists of its entire packet. -/
theorem two_missing {κ : Type} {J : Finset κ} {v : κ → Row m} {y : κ → Label m}
    {j : Fin m} {u d : Key m} {x : Label m} (ne : u ≠ d)
    (a : Fits I w z) (e : Missing I w j) (k : #I = m+1)
    (p : ∑ i ∈ I, z i = x + post u)
    (a' : Fits J v y) (e' : Missing J v j) (k' : #J = m+1)
    (p' : ∑ i ∈ J, y i = x + post d)
    (fail : ∀ i ∈ I, w i ≠ .inr (.inl u)) : Packet I w u := by
  apply get_all_strips fail
  intro l
  have eq := missing_tally a e (u,l)
  have eq' := missing_tally a' e' (u,l)
  rw [p,Prod.snd_add,Prod.snd_add,Pi.add_apply,Pi.add_apply,post_same] at eq
  rw [p',Prod.snd_add,Prod.snd_add,Pi.add_apply,Pi.add_apply,post_other ne,add_zero] at eq'
  rw [eq'] at eq
  have t : tally J v (u,l) + 1 = tally I w (u,l) :=
    read_eq (i := (j,.inr (u,l))) (by have := tally_le J v (u,l); omega)
      (by have := tally_le I w (u,l); omega)
      (by rw [Nat.cast_add,Nat.cast_one]; exact eq)
  omega

end
end RichBasis.Powers
