import RichBasis.Linear.Pairs
import RichBasis.Linear.Residues

/-!
# Forced labels and arbitrarily many forced pins
-/

namespace RichBasis.Linear

variable {B : Set ℕ} {n x y N L : ℕ}

theorem dense_pair (sub : Inside B) (bx : x ∈ B) (by' : y ∈ B)
    (hr : pair (x+y) = 0) : tag x = 0 ∧ tag y = 0 := by
  rw [tag_add] at hr
  exact (safe_pair _ (sub x bx).label _ (sub y by').label).1 hr

theorem test_forces {j : ℕ} (sub : Inside B) (rep : Three B (test j)) :
    pin j ∈ B := by
  obtain ⟨x,bx,y,by',z,bz,e,r⟩ := rep.classify sub
  obtain ⟨t,v⟩ := test_data j
  obtain ⟨a,ba,ha,m,hm,u,bu,w,bw,hw⟩ := reorder bx by' bz e (r.2.2.2.2.2.2.2.2.1 t v)
  obtain ⟨i,h⟩ := (sub a ba).spike ha
  have h0 := complement (a := a) (n := test j) (by omega) (by decide : 0 < 29)
    (by rw [t,ha])
  rw [show test j - a = u+w by omega] at h0
  obtain ⟨tu,tw⟩ := dense_pair sub bu bw h0
  have hij := unique_pin (i := i) (j := j) ((sub u bu).dense tu) ((sub w bw).dense tw)
    (by omega)
  rwa [← hij,← h]

theorem Covers.pin_mem (cover : Covers B N) (sub : Inside B)
    {j : ℕ} (large : N ≤ scale j) : pin j ∈ B :=
  test_forces sub (cover _ (by unfold test; omega))

theorem Covers.every_nonzero (cover : Covers B N) (sub : Inside B)
    (t : ℕ) (ht : t ∈ sparse) (nt : t ≠ 5) : ∃ a ∈ B, tag a = t := by
  obtain ⟨r,hr,f⟩ : ∃ r ∈ [4,21,23,27,7], ∀ i j k, Rules r 1 i j k → Has t i j k := by
    simp only [sparse,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with h|h|h|h|h|h|h|h|h <;> subst t
    · exact ⟨4,by decide,fun _ _ _ u => ((u.2.2.2.2.2.2.2.2.2.2 rfl).1 rfl).1⟩
    · exact ⟨4,by decide,fun _ _ _ u => ((u.2.2.2.2.2.2.2.2.2.2 rfl).1 rfl).2⟩
    · contradiction
    · exact ⟨7,by decide,fun _ _ _ u => (u.2.2.2.2.2.2.2.2.2.2 rfl).2.2.2.2 rfl⟩
    · exact ⟨21,by decide,fun _ _ _ u => ((u.2.2.2.2.2.2.2.2.2.2 rfl).2.1 rfl).2⟩
    · exact ⟨23,by decide,fun _ _ _ u => ((u.2.2.2.2.2.2.2.2.2.2 rfl).2.2.1 rfl).2⟩
    · exact ⟨21,by decide,fun _ _ _ u => ((u.2.2.2.2.2.2.2.2.2.2 rfl).2.1 rfl).1⟩
    · exact ⟨23,by decide,fun _ _ _ u => ((u.2.2.2.2.2.2.2.2.2.2 rfl).2.2.1 rfl).1⟩
    · exact ⟨27,by decide,fun _ _ _ u => (u.2.2.2.2.2.2.2.2.2.2 rfl).2.2.2.1 rfl⟩
  have small : ∀ i ∈ [4,21,23,27,7], i < 29 := by decide
  obtain ⟨m,hm,tm,cm⟩ := target N (small _ hr) (by decide : 1 < 13)
  obtain ⟨x,bx,y,by',z,bz,e,rules⟩ := (cover m hm).classify sub
  rw [tm,cm] at rules
  obtain ⟨a,ba,ha,_⟩ := reorder bx by' bz e (f _ _ _ rules)
  exact ⟨a,ba,ha⟩

theorem Covers.other_colour (cover : Covers B N) (sub : Inside B) (b : ℕ) :
    ∃ a ∈ B, tag a = 0 ∧ col a ≠ b := by
  obtain ⟨v,hv,v0,vb⟩ : ∃ v, v < 13 ∧ v ≠ 0 ∧ v ≠ (b+b)%13 := by
    by_cases h : (b+b)%13 = 1
    · exact ⟨2,by decide,by decide,by omega⟩
    · exact ⟨1,by decide,by decide,Ne.symm h⟩
  obtain ⟨m,hm,tm,cm⟩ := double_target N hv
  obtain ⟨x,bx,y,by',e⟩ := zero_pair cover sub hm tm (.inl (by omega))
  subst m
  obtain ⟨tx,ty⟩ := dense_pair sub bx by' tm
  by_cases ne : col x ≠ b
  · exact ⟨x,bx,tx,ne⟩
  · refine ⟨y,by',ty,fun h => vb ?_⟩
    rw [← cm,col_add,not_ne_iff.mp ne,h]

/-- Only initial pins are discarded. -/
def keep (B : Set ℕ) (L : ℕ) : Set ℕ := {x | x ∈ B ∧ (tag x = 5 → L ≤ x)}

theorem Inside.keep (sub : Inside B) (L : ℕ) : Inside (Linear.keep B L) :=
  fun x hx => sub x hx.1

theorem keep_of_ne (L : ℕ) (bx : x ∈ B) (h : tag x ≠ 5) : x ∈ keep B L :=
  ⟨bx,fun e => (h e).elim⟩

theorem keep_pair (sub : Inside B) (h : Two B n) (t : pair n ∈ guarded)
    (large : L + 377 ≤ n) : Two (keep B L) n := by
  obtain ⟨x,bx,y,by',e⟩ := h
  subst n
  rw [tag_add] at t
  have sx := sub x bx
  have sy := sub y by'
  have data := safe_pair _ sx.label _ sy.label
  have bd : ∀ a, Point a → tag a = 7 → a ≤ 377 := by
    intro a ha ht
    have hh := ha.fixed (by rw [ht]; decide)
    rw [ht] at hh
    change a = 377 ∨ (7 = 7 ∧ a = 0) at hh
    omega
  exact ⟨x,⟨bx,fun hx => by have := bd y sy (data.2.1 t hx); omega⟩,
    y,⟨by',fun hy => by have := bd x sx (data.2.2 t hy); omega⟩,rfl⟩

theorem keep_pin (cover : Covers B N) (sub : Inside B) {j : ℕ} (large : N+L ≤ scale j) :
    pin j ∈ keep B L :=
  ⟨cover.pin_mem sub (j := j) (by omega),fun _ => by unfold pin; omega⟩

theorem keep_label (cover : Covers B N) (sub : Inside B) (L : ℕ)
    (t : ℕ) (ht : t ∈ labels) : ∃ a ∈ keep B L, tag a = t := by
  by_cases h : t = 5
  · subst t
    exact ⟨pin (N+L), keep_pin cover sub (by have := scale_min (N+L); omega),
      (pin_data _).1⟩
  obtain ⟨a,ba,ha⟩ : ∃ a ∈ B, tag a = t := by
    rcases List.mem_cons.mp ht with h'|h'
    · obtain ⟨a,ba,ta,_⟩ := cover.other_colour sub 1
      exact ⟨a,ba,ta.trans h'.symm⟩
    · exact cover.every_nonzero sub t h' h
  exact ⟨a,keep_of_ne L ba (by omega),ha⟩

theorem bounded_list {P : ℕ → ℕ → Prop} (s : List ℕ)
    (h : ∀ i ∈ s, ∃ x, P i x) : ∃ D, ∀ i ∈ s, ∃ x ≤ D, P i x := by
  induction s with
  | nil => exact ⟨0,by simp⟩
  | cons a s ih =>
    obtain ⟨x,hx⟩ := h a (by simp)
    obtain ⟨M,hM⟩ := ih fun i hi => h i (List.mem_cons_of_mem a hi)
    refine ⟨M+x,fun i hi => ?_⟩
    rcases List.mem_cons.mp hi with rfl|hi
    · exact ⟨x,by omega,hx⟩
    · obtain ⟨y,hy,py⟩ := hM i hi
      exact ⟨y,by omega,py⟩

end RichBasis.Linear
