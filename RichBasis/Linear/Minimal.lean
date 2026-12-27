import RichBasis.Linear.Removal

/-!
# No minimal subbasis, with or without padding by zero
-/

namespace RichBasis.Linear

open Filter

variable {B : Set ℕ} {n N : ℕ}

theorem pad_two {T : Multiset ℕ} (hm : ∀ x ∈ T, x ∈ B) (hc : T.card ≤ 2)
    (hs : T.sum = n) : Two (insert 0 B) n := by
  have h : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 := by omega
  rcases h with h|h|h
  · obtain rfl := Multiset.card_eq_zero.mp h
    subst n
    exact ⟨0,by simp,0,by simp,by simp⟩
  · obtain ⟨x,rfl⟩ := Multiset.card_eq_one.mp h
    subst n
    exact ⟨x,Set.mem_insert_of_mem _ (hm x (by simp)),0,by simp,by simp⟩
  · obtain ⟨x,y,rfl⟩ := Multiset.card_eq_two.mp h
    subst n
    exact ⟨x,Set.mem_insert_of_mem _ (hm x (by simp)),
      y,Set.mem_insert_of_mem _ (hm y (by simp)),by simp⟩

theorem decode {T : Multiset ℕ} (hm : ∀ x ∈ T, x ∈ B) (hc : T.card = 3)
    (hs : T.sum = n) : Three B n := by
  obtain ⟨x,y,z,rfl⟩ := Multiset.card_eq_three.mp hc
  subst n
  exact ⟨x,hm x (by simp),y,hm y (by simp),z,hm z (by simp),by simp [add_assoc]⟩

theorem basis_pad (hb : Basis B 3) : ∃ N, Covers (insert 0 B) N := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp hb
  refine ⟨M,fun n hn => ?_⟩
  obtain ⟨T,hm,hc,hs⟩ := hM n hn
  rcases Nat.eq_or_lt_of_le hc with e|e
  · exact decode (T := T) (fun x hx => Set.mem_insert_of_mem _ (hm x hx)) e hs
  · simpa only [zero_add] using
      prepend (x := 0) (by simp) (pad_two hm (by omega) hs)

theorem exact_decode (hb : Exact B 3) : ∃ N, Covers B N := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp hb
  refine ⟨M,fun n hn => ?_⟩
  obtain ⟨T,hm,hc,hs⟩ := hM n hn
  exact decode hm hc hs

theorem to_exact (cover : Covers B N) : Exact B 3 := by
  apply eventually_atTop.mpr
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨x,bx,y,by',z,bz,e⟩ := cover n hn
  exact ⟨{x,y,z},by simp [bx,by',bz],by simp,by simp [← e,add_assoc]⟩

theorem unpad (cover : Covers (insert 0 B) N) : Basis B 3 := by
  have split : ∀ x ∈ insert (0 : ℕ) B, ∃ T : Multiset ℕ,
      (∀ y ∈ T, y ∈ B) ∧ T.card ≤ 1 ∧ T.sum = x := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl|h
    · exact ⟨0,by simp⟩
    · exact ⟨{x},by simp [h]⟩
  apply eventually_atTop.mpr
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨x,bx,y,by',z,bz,e⟩ := cover n hn
  obtain ⟨X,hx,cx,sx⟩ := split x bx
  obtain ⟨Y,hy,cy,sy⟩ := split y by'
  obtain ⟨Z,hz,cz,sz⟩ := split z bz
  refine ⟨X+Y+Z,?_,?_,?_⟩
  · intro a ha
    simp only [Multiset.mem_add] at ha
    rcases ha with (h|h)|h
    · exact hx a h
    · exact hy a h
    · exact hz a h
  · rw [Multiset.card_add,Multiset.card_add]
    omega
  · rwa [Multiset.sum_add,Multiset.sum_add,sx,sy,sz]

theorem padded_inside (s : B ⊆ A) : Inside (insert 0 B) := by
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl|h
  · exact zero_point
  · exact (s h).1

theorem no_short {T : Multiset ℕ} (hm : ∀ x ∈ T, x ∈ A) (hc : T.card ≤ 2)
    (hs : T.sum = n) (tn : tri n = 5) (cn : col n = 10) : False := by
  obtain ⟨x,bx,y,by',e⟩ := pad_two hm hc hs
  have sx := padded_inside (Set.Subset.refl A) _ bx
  have sy := padded_inside (Set.Subset.refl A) _ by'
  have r : pair n = 27 := by unfold tri at tn; unfold pair; omega
  have htab : ∀ i ∈ labels, ∀ j ∈ labels, (i+j)%29 = 27 →
      i ≠ 0 ∧ j ≠ 0 ∧ (colour i+colour j)%13 ≠ 10 := by decide
  rw [← e,tag_add] at r
  obtain ⟨tx,ty,v⟩ := htab _ sx.label _ sy.label r
  rw [← e,col_add,sx.tint tx,sy.tint ty] at cn
  exact v cn

theorem order_three : ¬ Basis A 2 := by
  intro h
  obtain ⟨N,c⟩ := eventually_atTop.mp h
  obtain ⟨n,hn,tn,cn⟩ := target N (by decide : 5 < 29) (by decide : 10 < 13)
  obtain ⟨T,hm,hc,hs⟩ := c n hn
  exact no_short hm hc hs tn cn

theorem pin_pos (j : ℕ) : pin j ≠ 0 := by unfold pin; omega

/-- In every at-most-three subbasis, all sufficiently late pins are
present. Each individual pin can be deleted. -/
theorem arbitrary_subbasis (s : B ⊆ A) (hb : Basis B 3) :
    (∀ᶠ j in atTop, pin j ∈ B) ∧ ∀ j, Basis (B \ {pin j}) 3 := by
  obtain ⟨M,cover⟩ := basis_pad hb
  have sub := padded_inside s
  constructor
  · apply eventually_atTop.mpr
    refine ⟨M,fun j hj => ?_⟩
    exact (Set.mem_insert_iff.mp (cover.pin_mem sub (j := j)
      (by have := scale_min j; omega))).resolve_left (pin_pos j)
  · intro j
    obtain ⟨K,h⟩ := delete_pin cover sub j
    have e : insert 0 B \ {pin j} = insert 0 (B \ {pin j}) := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      have := pin_pos j
      constructor
      · exact fun a => a.1.imp_right (fun b => ⟨b,a.2⟩)
      · rintro (rfl|⟨a,b⟩)
        · exact ⟨.inl rfl,Ne.symm this⟩
        · exact ⟨.inr a,b⟩
    rw [e] at h
    exact unpad h

theorem Covers.mono {C : Set ℕ} (h : Covers B N) (s : B ⊆ C) : Covers C N := by
  intro n hn
  obtain ⟨x,bx,y,by',z,bz,e⟩ := h n hn
  exact ⟨x,s bx,y,s by',z,s bz,e⟩

/-- Every subbasis, when restricted to deletions of pins alone,
has the finite-deletion criterion. -/
theorem pin_criterion (s : B ⊆ A) (hb : Basis B 3) (I : Set ℕ) :
    Basis (B \ (pin '' I)) 3 ↔ I.Finite := by
  constructor
  · intro h
    have sub : B \ (pin '' I) ⊆ A := fun _ hx => s hx.1
    obtain ⟨K,hk⟩ := eventually_atTop.mp (arbitrary_subbasis sub h).1
    apply (Set.finite_Iio K).subset
    intro j hj
    exact lt_of_not_ge (fun e => (hk j e).2 ⟨j,hj,rfl⟩)
  · intro h
    obtain ⟨L,hL⟩ := (h.image pin).bddAbove
    obtain ⟨K,hk⟩ := basis_pad hb
    obtain ⟨M,hm⟩ := covers_keep hk (padded_inside s) (L+1)
    apply unpad (N := M)
    apply hm.mono
    intro x hx
    rcases Set.mem_insert_iff.mp hx.1 with h|h
    · exact Set.mem_insert_iff.mpr (.inl h)
    · refine Set.mem_insert_iff.mpr (.inr ⟨h,?_⟩)
      rintro ⟨j,hj,rfl⟩
      have u : pin j ≤ L := hL ⟨j,hj,rfl⟩
      have v := hx.2 (pin_data j).1
      omega

theorem no_minimal : ¬ ∃ B ⊆ A, Minimal Basis B 3 := by
  rintro ⟨B,s,h,m⟩
  obtain ⟨p,d⟩ := arbitrary_subbasis s h
  obtain ⟨j,hj⟩ := p.exists
  exact m _ hj (d j)

theorem no_minimal_exact : ¬ ∃ B ⊆ A, Minimal Exact B 3 := by
  rintro ⟨B,s,h,m⟩
  obtain ⟨K,cover⟩ := exact_decode h
  have sub : Inside B := fun x hx => (s hx).1
  have p := cover.pin_mem sub (j := K) (by have := scale_min K; omega)
  obtain ⟨M,hM⟩ := delete_pin cover sub K
  exact m _ p (to_exact hM)

end RichBasis.Linear
