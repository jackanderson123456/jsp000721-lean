import RichBasis.Linear.Forced

/-!
# Every subbasis can discard arbitrarily long initial segments of the pins
-/

namespace RichBasis.Linear

set_option maxRecDepth 5000

variable {B : Set ℕ} {N L n D a : ℕ}

structure Stock (B : Set ℕ) (D : ℕ) : Prop where
  row : ∀ t ∈ labels, ∃ a ≤ D, a ∈ B ∧ tag a = t
  alt : ∀ b < 13, ∃ a ≤ D, a ∈ B ∧ tag a = 0 ∧ col a ≠ b

theorem stock (cover : Covers B N) (sub : Inside B) (L : ℕ) :
    ∃ D, Stock (keep B L) D := by
  obtain ⟨d,hd⟩ := bounded_list (P := fun t a => a ∈ keep B L ∧ tag a = t)
    labels (keep_label cover sub L)
  obtain ⟨e,he⟩ := bounded_list
    (P := fun b a => a ∈ B ∧ tag a = 0 ∧ col a ≠ b)
    (List.range 13) (fun b _ => cover.other_colour sub b)
  refine ⟨d+e,⟨?_,?_⟩⟩
  · intro t ht
    obtain ⟨a,h,u⟩ := hd t ht
    exact ⟨a,by omega,u⟩
  · intro b hb
    obtain ⟨a,h,ba,ta,ca⟩ := he b (List.mem_range.mpr hb)
    exact ⟨a,by omega,keep_of_ne _ ba (by omega),ta,ca⟩

theorem via_zero (cover : Covers B N) (sub : Inside B)
    (ba : a ∈ keep B L) (ha : a+(N+L+377) ≤ n)
    (t : tri n = tag a) (ok : col n ≠ col a ∨ ¬ Blocked (n-a)) :
    Three (keep B L) n := by
  have h : pair (n-a) = 0 := complement (by omega) (by decide)
    (by rw [t,add_zero,Nat.mod_eq_of_lt (tag_lt _)])
  apply reinsert ba (by omega)
  apply keep_pair (L := L) (n := n-a) sub _ (by rw [h]; decide) (by omega)
  apply zero_pair cover sub (by omega) h
  exact ok.imp_left (no_colour_match (by omega))

theorem special_case (cover : Covers B N) (sub : Inside B)
    (hn : N ≤ n) (sp : tri n ∈ special) (cs : col n = colour (tri n)) :
    Three (keep B L) n := by
  obtain ⟨x,bx,y,by',z,bz,e,r⟩ := (cover n hn).classify sub
  have h := r.2.2.2.2.2.2.2.2.2.1 sp cs
  exact ⟨x,keep_of_ne _ bx (fun u => h (.inl u)),
    y,keep_of_ne _ by' (fun u => h (.inr (.inl u))),
    z,keep_of_ne _ bz (fun u => h (.inr (.inr u))),e⟩

theorem via_pin {j : ℕ} (cover : Covers B N) (sub : Inside B)
    (s : Stock (keep B L) D) (big : D+N+L+377 ≤ scale j)
    (lo : 400 * scale j ≤ n) (hi : n ≤ 4000000 * scale j) (t : tri n = 5) :
    Three (keep B L) n := by
  obtain ⟨a,u,ba,ta⟩ := s.row 5 (by decide)
  by_cases bad : Blocked (n-a)
  · obtain ⟨h,f⟩ := escape lo hi (by omega : a ≤ scale j) bad
    exact via_zero (n := n) (L := L) cover sub (keep_pin (j := j) cover sub (by omega))
      (by omega) (t.trans (pin_data j).1.symm) (.inr f)
  · exact via_zero (n := n) (L := L) cover sub ba (by omega) (t.trans ta.symm) (.inr bad)

/-- The cutoff L is arbitrary and the threshold on represented integers
may depend on L and on the given subset B. -/
theorem covers_keep (cover : Covers B N) (sub : Inside B) (L : ℕ) :
    ∃ M, Covers (keep B L) M := by
  obtain ⟨D,s⟩ := stock cover sub L
  refine ⟨4000000 * (scale 1+D+N+L+377),?_⟩
  intro n hn
  obtain ⟨j,lo,hi⟩ := tiled n (by omega)
  rcases routing _ (List.mem_range.mpr (tri_lt n)) with t|t|t|⟨w,hw,t,ht,rt⟩
  · obtain ⟨a,u,ba,ta,ca⟩ := s.alt _ (col_lt n)
    exact via_zero (n := n) (L := L) cover sub ba (by omega) (t.trans ta.symm) (.inl (Ne.symm ca))
  · exact via_pin cover sub s (by omega) lo hi t
  · by_cases cs : col n = colour (tri n)
    · exact special_case cover sub (by omega) t cs
    · have inc : ∀ r ∈ special, r ∈ labels ∧ r ≠ 0 := by decide
      obtain ⟨ht,ne⟩ := inc _ t
      obtain ⟨a,u,ba,ta⟩ := s.row _ ht
      have c := (sub a ba.1).tint (ta ▸ ne)
      rw [ta] at c
      exact via_zero (n := n) (L := L) cover sub ba (by omega) ta.symm (.inl (by rwa [c]))
  · obtain ⟨a,u,ba,ta⟩ := s.row _ ht
    have r := tri_lt n
    have h : pair (n-a) = w := complement (by omega) (by omega)
      (by rw [ta,add_comm t,rt,Nat.mod_eq_of_lt r])
    apply reinsert ba (by omega)
    apply keep_pair (L := L) (n := n-a) sub _ _ (by omega)
    · exact wing_pair cover sub (by omega) (h ▸ hw)
    · rw [h]
      exact List.mem_cons_of_mem _ hw

theorem delete_pin (cover : Covers B N) (sub : Inside B) (j : ℕ) :
    ∃ M, Covers (B \ {pin j}) M := by
  obtain ⟨M,h⟩ := covers_keep cover sub (pin j+1)
  refine ⟨M,?_⟩
  have inc : keep B (pin j+1) ⊆ B \ {pin j} := by
    intro x hx
    refine ⟨hx.1,fun e => ?_⟩
    have he : x = pin j := e
    subst x
    have := hx.2 (pin_data _ |>.1)
    omega
  intro n hn
  obtain ⟨x,bx,y,by',z,bz,e⟩ := h n hn
  exact ⟨x,inc bx,y,inc by',z,inc bz,e⟩

end RichBasis.Linear
