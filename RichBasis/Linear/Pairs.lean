import RichBasis.Linear.Tables
import RichBasis.Linear.Geometry

/-!
# What every sufficiently complete subset has to represent

A representation at a translated argument forces the translating
element. Two translations with complementary exceptional colours
provide a pair representation. For label zero there is one remaining
exception, described by `Blocked`.
-/

namespace RichBasis.Linear

def Two (B : Set ℕ) (n : ℕ) : Prop :=
  ∃ x ∈ B, ∃ y ∈ B, x+y = n

def Three (B : Set ℕ) (n : ℕ) : Prop :=
  ∃ x ∈ B, ∃ y ∈ B, ∃ z ∈ B, x+y+z = n

def Covers (B : Set ℕ) (N : ℕ) : Prop := ∀ n ≥ N, Three B n

def Inside (B : Set ℕ) : Prop := ∀ x ∈ B, Point x

variable {B : Set ℕ} {n x y z N : ℕ}

theorem prepend (h : x ∈ B) (p : Two B n) : Three B (x+n) := by
  obtain ⟨y,hy,z,hz,e⟩ := p
  exact ⟨x,h,y,hy,z,hz,by omega⟩

theorem reinsert (h : x ∈ B) (s : x ≤ n) (p : Two B (n-x)) : Three B n := by
  simpa only [Nat.add_sub_of_le s] using prepend h p

theorem reorder (bx : x ∈ B) (by' : y ∈ B) (bz : z ∈ B)
    (e : x+y+z = n) {t : ℕ} (h : Has t (tag x) (tag y) (tag z)) :
    ∃ a ∈ B, tag a = t ∧ ∃ m, a+m = n ∧ Two B m := by
  rcases h with h|h|h
  · exact ⟨x,bx,h,y+z,by omega,y,by',z,bz,rfl⟩
  · exact ⟨y,by',h,x+z,by omega,x,bx,z,bz,rfl⟩
  · exact ⟨z,bz,h,x+y,by omega,x,bx,y,by',rfl⟩

theorem Three.classify (rep : Three B n) (sub : Inside B) :
    ∃ x ∈ B, ∃ y ∈ B, ∃ z ∈ B, x+y+z = n ∧
      Rules (tri n) (col n) (tag x) (tag y) (tag z) := by
  have ecase : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a+b+c = n → tag a = 0 →
      ∃ x ∈ B, ∃ y ∈ B, ∃ z ∈ B, x+y+z = n ∧
        Rules (tri n) (col n) (tag x) (tag y) (tag z) := by
    intro a ba b bb c bc h hz
    refine ⟨a,ba,b,bb,c,bc,h,?_⟩
    rw [← h,tri_add,hz]
    exact zero_table _ (sub b bb).label _ (sub c bc).label _ (List.mem_range.mpr (col_lt _))
  obtain ⟨x,bx,y,by',z,bz,e⟩ := rep
  by_cases hx : tag x = 0
  · exact ecase x bx y by' z bz e hx
  by_cases hy : tag y = 0
  · exact ecase y by' x bx z bz (by omega) hy
  by_cases hz : tag z = 0
  · exact ecase z bz x bx y by' (by omega) hz
  have sx := sub x bx
  have sy := sub y by'
  have sz := sub z bz
  refine ⟨x,bx,y,by',z,bz,e,?_⟩
  rw [← e, tri_add, col_three, sx.tint hx, sy.tint hy, sz.tint hz]
  exact sparse_table _ ((List.mem_cons.mp sx.label).resolve_left hx)
    _ ((List.mem_cons.mp sy.label).resolve_left hy)
    _ ((List.mem_cons.mp sz.label).resolve_left hz)

/-- Translating back after identifying a singleton label. -/
theorem recover {t : ℕ} (sub : Inside B) (bx : x ∈ B) (by' : y ∈ B) (bz : z ∈ B)
    (e : x+y+z = anchor t+n) (ht : t ∈ controls) (ne : t ≠ 7)
    (h : Has t (tag x) (tag y) (tag z)) : Two B n := by
  obtain ⟨a,ba,ha,m,hm,p⟩ := reorder bx by' bz e h
  have ea := (sub a ba).unique ht ne ha
  rwa [show n = m by omega]

theorem shift_data {t w : ℕ} (ht : t ∈ controls) (hw : pair n = w)
    (hs : t+w < 29) :
    tri (anchor t+n) = t+w ∧ col (anchor t+n) = (colour t+col n)%13 := by
  rw [pair_add,col_add,(tag_anchor ht).1,(tag_anchor ht).2.1,hw,Nat.mod_eq_of_lt hs]
  exact ⟨rfl,rfl⟩

theorem Covers.translated (cover : Covers B N) (sub : Inside B)
    (hn : N ≤ n) (t : ℕ) :
    ∃ x ∈ B, ∃ y ∈ B, ∃ z ∈ B, x+y+z = anchor t+n ∧
      Rules (tri (anchor t+n)) (col (anchor t+n)) (tag x) (tag y) (tag z) :=
  (cover (anchor t+n) (by omega)).classify sub

theorem zero_pair (cover : Covers B N) (sub : Inside B)
    (hn : N ≤ n) (hr : pair n = 0) (ok : col n ≠ 0 ∨ ¬ Blocked n) : Two B n := by
  have hc := col_lt n
  have L : 3 ∈ controls := by decide
  have R : 9 ∈ controls := by decide
  by_cases b : col n ∈ secondBad 0
  · obtain ⟨x,bx,y,by',z,bz,e,r⟩ := cover.translated sub hn 3
    obtain ⟨t,v⟩ := shift_data L hr (by decide)
    rw [t,v] at r
    rcases r.1 rfl with h|⟨bad,u⟩
    · exact recover sub bx by' bz e L (by decide) h
    · change (0+col n)%13 ∈ firstBad 0 at bad
      rw [zero_add,Nat.mod_eq_of_lt hc] at bad
      have f := outside_zero _ (List.mem_range.mpr hc)
      have zc := ((f.resolve_left (not_not.mpr bad)).resolve_left (not_not.mpr b))
      obtain ⟨a₁,a₂,a₃⟩ := u (by rw [zc]; rfl)
      apply False.elim
      apply ok.resolve_left (not_not.mpr zc)
      exact ⟨x,y,z,(sub x bx).wing a₁,(sub y by').wing a₂,(sub z bz).wing a₃,
        by rw [e,add_comm]; rfl⟩
  · obtain ⟨x,bx,y,by',z,bz,e,r⟩ := cover.translated sub hn 9
    obtain ⟨t,v⟩ := shift_data R hr (by decide)
    rw [t,v] at r
    rcases r.2.1 rfl with h|h
    · exact recover sub bx by' bz e R (by decide) h
    · have : ((colour 9+col n)%13+7)%13 = col n := by
        change ((6+col n)%13+7)%13 = col n
        omega
      exact (b (this ▸ h)).elim

theorem wing_pair (cover : Covers B N) (sub : Inside B)
    (hn : N ≤ n) (hr : pair n ∈ wings) : Two B n := by
  have hc := col_lt n
  have data : ∀ w ∈ wings, left w ∈ controls ∧ right w ∈ controls ∧
      left w ≠ 7 ∧ right w ≠ 7 ∧ left w + w < 29 ∧ right w + w < 29 := by decide
  obtain ⟨L,R,nl,nr,sl,sr⟩ := data _ hr
  rcases outside_one_side _ hr _ (List.mem_range.mpr hc) with b|b
  · obtain ⟨x,bx,y,by',z,bz,e,r⟩ := cover.translated sub hn (left (pair n))
    obtain ⟨t,v⟩ := shift_data L (n := n) rfl sl
    rw [t,v] at r
    apply recover sub bx by' bz e L nl
    simp only [wings,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with h|h|h <;> rw [h] at r b ⊢
    · exact (r.2.2.1 rfl).resolve_right (by
        change (0+col n)%13 ∉ firstBad 1
        rwa [zero_add,Nat.mod_eq_of_lt hc])
    · exact (r.2.2.2.2.1 rfl).resolve_right (by
        change ((6+col n)%13+7)%13 ∉ firstBad 12
        rwa [show ((6+col n)%13+7)%13 = col n by omega])
    · exact (r.2.2.2.2.2.2.1 rfl).resolve_right (by
        change ((9+col n)%13+4)%13 ∉ firstBad 13
        rwa [show ((9+col n)%13+4)%13 = col n by omega])
  · obtain ⟨x,bx,y,by',z,bz,e,r⟩ := cover.translated sub hn (right (pair n))
    obtain ⟨t,v⟩ := shift_data R (n := n) rfl sr
    rw [t,v] at r
    apply recover sub bx by' bz e R nr
    simp only [wings,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with h|h|h <;> rw [h] at r b ⊢
    · exact (r.2.2.2.1 rfl).resolve_right (by
        change ((9+col n)%13+4)%13 ∉ secondBad 1
        rwa [show ((9+col n)%13+4)%13 = col n by omega])
    · exact (r.2.2.2.2.2.1 rfl).resolve_right (by
        change (0+col n)%13 ∉ secondBad 12
        rwa [zero_add,Nat.mod_eq_of_lt hc])
    · exact (r.2.2.2.2.2.2.2.1 rfl).resolve_right (by
        change (0+col n)%13 ∉ secondBad 13
        rwa [zero_add,Nat.mod_eq_of_lt hc])

end RichBasis.Linear
