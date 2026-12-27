import RichBasis.Powers.Missing

/-!
# Representations meeting every axis

With m terms there must be one arm on each axis. With m+1
terms we can isolate a single additional term. Private translates
of the palette then identify that term.
-/

namespace RichBasis.Powers

open Finset
noncomputable section
variable {m : ℕ}
variable {ι : Type} {I : Finset ι} {w : ι → Row m} {z : ι → Label m}

theorem arm_sum {f : Fin m → Label m} (a : ∀ j, Arm j (f j)) :
    Core (∑ j, f j) ∧ ∀ j, (∑ j, f j).2.1 j = (f j).2.1 j ∧
      (∑ j, f j).2.2 j = (f j).2.2 j := by
  have h (j : Fin m) : (∑ j, f j).2.1 j = (f j).2.1 j := by
    rw [Prod.snd_sum,Prod.fst_sum,sum_apply]
    exact sum_eq_single_of_mem j (mem_univ _) fun k _ h => ((a k).2.2 j h.symm).1
  refine ⟨⟨?_,fun j => by rw [h]; exact (a j).2.1⟩, fun j => ⟨h j,?_⟩⟩
  · rw [Prod.fst_sum]
    exact sum_eq_zero fun i _ => (a i).1
  · rw [Prod.snd_sum,Prod.snd_sum,sum_apply]
    exact sum_eq_single_of_mem j (mem_univ _) fun k _ h => ((a k).2.2 j h.symm).2

theorem all_arms [DecidableEq ι] (a : Fits I w z) (h : Full I w) :
    ∃ f : Fin m → ι, Function.Injective f ∧ univ.image f ⊆ I ∧
      (∀ j, w (f j) = .inl j) ∧ ∀ j, Arm j (z (f j)) := by
  choose f hf hw using h
  have inj : Function.Injective f := by
    intro i j e
    have t := congrArg w e
    rw [hw,hw] at t
    exact Sum.inl.inj t
  refine ⟨f,inj,image_subset_iff.mpr (fun j _ => hf j),hw,fun j => ?_⟩
  have t := a (f j) (hf j)
  rw [hw] at t
  exact t

theorem full_arms (a : Fits I w z) (h : Full I w) (k : #I = m) :
    ∀ i ∈ I, ∃ j, w i = .inl j ∧
      (∑ i ∈ I, z i).2.1 j = (z i).2.1 j ∧ (∑ i ∈ I, z i).2.2 j = (z i).2.2 j := by
  classical
  obtain ⟨f,inj,sub,hw,hf⟩ := all_arms a h
  have e : univ.image f = I := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin,k])
  rw [← e,sum_image inj.injOn]
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact ⟨j,hw j,(arm_sum hf).2 j⟩

theorem full_extra (a : Fits I w z) (h : Full I w) (k : #I = m+1) :
    ∃ i ∈ I, ∃ x, Core x ∧ ∑ i ∈ I, z i = x + z i ∧
      ∀ l ∈ I, l ≠ i → ∃ j, w l = .inl j := by
  classical
  obtain ⟨f,inj,sub,hw,hf⟩ := all_arms a h
  have e : #(univ.image f) = m := by rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  obtain ⟨i,hi,ni⟩ := exists_mem_notMem_of_card_lt_card (show #(univ.image f) < #I by omega)
  have eq : insert i (univ.image f) = I :=
    eq_of_subset_of_card_le (insert_subset hi sub) (by rw [card_insert_of_notMem ni,e,k])
  refine ⟨i,hi,_,(arm_sum hf).1,?_,fun l hl ne => ?_⟩
  · rw [← eq,sum_insert ni,sum_image inj.injOn,add_comm]
  · rw [← eq] at hl
    obtain ⟨j,_,rfl⟩ := mem_image.mp ((mem_insert.mp hl).resolve_left ne)
    exact ⟨j,hw j⟩

theorem core_no_pin (a : Fits I w z) (k : #I = m) (h : Core (∑ i ∈ I, z i)) :
    ∀ i ∈ I, w i ≠ needle m := by
  by_cases f : Full I w
  · intro i hi
    obtain ⟨j,e,_⟩ := full_arms a f k i hi
    rw [e]
    simp [needle]
  · obtain ⟨j,e⟩ := not_full f
    exact no_pin_of_missing a e k h

def Private (x : Label m) (c : Fin m → Color m) : Prop :=
  ∀ j, ∀ y ∈ palette j, ∀ d, y + tip j d = x.2.1 j + tip j (c j) → d = c j

theorem private_exists {x : Label m} (hx : Core x) : ∃ c, Private x c := by
  choose c hc using fun j => palette_private (hx.2 j)
  exact ⟨c,fun j y hy d e => (hc j y hy d e).2⟩

theorem clean_private {x : Label m} (hx : Clean x) (c : Fin m → Color m) : Private x c := by
  intro j y hy d e
  rw [hx.1] at e
  exact (rho_private hy e).2

theorem private_key {x y : Label m} {u : Key m} {s : Special m}
    (cx : Core x) (p : Private x u.2) (cy : Core y)
    (e : y + label s = x + post u) : grid s = u := by
  apply Prod.ext
  · have he := congrArg Prod.fst e
    rw [Prod.fst_add,Prod.fst_add,cy.1,cx.1,zero_add,zero_add] at he
    exact he
  · exact funext fun j => p j _ (cy.2 j) _ (congrFun
      (congrArg (fun z : Label m => z.2.1) e) j)

theorem force_full {x : Label m} {u : Key m} (a : Fits I w z)
    (h : Full I w) (k : #I = m+1) (hx : Core x) (p : Private x u.2) (hu : Alone u)
    (eq : ∑ i ∈ I, z i = x + post u) : ∃ i ∈ I, w i = .inr (.inl u) := by
  obtain ⟨i,hi,y,cy,e,_⟩ := full_extra a h k
  have f := a i hi
  have he := e.symm.trans eq
  refine ⟨i,hi,?_⟩
  rcases hw : w i with j|s <;> rw [hw] at f
  · have t := congrArg Prod.fst he
    rw [Prod.fst_add,Prod.fst_add,cy.1,hx.1,zero_add,zero_add,f.1] at t
    exact (hu.1 (congrArg Prod.fst t.symm)).elim
  · rw [f.2] at he
    exact congrArg Sum.inr (get_anchor hu (private_key hx p cy he))

/-- The test label forces an anchor of the pin row. -/
theorem require_pin (a : Fits I w z) (k : #I = m+1)
    (eq : ∑ i ∈ I, z i = red m + post (pinKey m)) :
    ∃ i ∈ I, w i = needle m := by
  by_cases h : Full I w
  · exact force_full a h k (core_red m) (clean_private (clean_red m) _) (alone_pin m) eq
  obtain ⟨j,hj⟩ := not_full h
  have t := missing_tally a hj (pinKey m,0)
  rw [eq,Prod.snd_add,Prod.snd_add,Pi.add_apply,Pi.add_apply,post_same] at t
  have p : 0 < tally I w (pinKey m,0) := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero] at t
    have u : (1:ℕ) = 0 := read_eq (i := (j,.inr (pinKey m,0))) (by omega) (by omega)
      (by rw [Nat.cast_one,Nat.cast_zero]; simpa [red] using t)
    omega
  obtain ⟨i,hi,hb⟩ := tally_pos.mp p
  exact ⟨i,hi,(hasPinBit (a i hi) _).mp hb⟩


theorem preserve_clean {x : Label m} {s : Special m} (a : Fits I w z)
    (k : #I = m+1) (cx : Core x) (hx : Clean x) (ok : Allowed s)
    (ne : grid s ≠ pinKey m) (eq : ∑ i ∈ I, z i = x + label s) :
    ∀ i ∈ I, w i ≠ needle m := by
  intro i hi p
  by_cases h : Full I w
  · obtain ⟨l,hl,y,cy,e,f⟩ := full_extra a h k
    have li : i = l := by
      by_contra il
      obtain ⟨j,t⟩ := f i hi il
      rw [p] at t
      contradiction
    subst l
    have t := a i hi
    rw [p] at t
    have u : z i = post (pinKey m) := t.2
    have r := e.symm.trans eq
    rw [u] at r
    apply ne
    apply Prod.ext
    · have he := congrArg Prod.fst r
      rw [Prod.fst_add,Prod.fst_add,cy.1,cx.1,zero_add,zero_add] at he
      exact he.symm
    · exact funext fun j => (clean_private hx (grid s).2 j _ (cy.2 j) _
        (congrFun (congrArg (fun z : Label m => z.2.1) r) j)).symm
  · obtain ⟨j,hj⟩ := not_full h
    have f : ¬ hasBit (pinKey m,0) (.inr s) := by
      intro b
      have g := (hasPinBit (w := .inr s) (z := label s) ⟨ok,rfl⟩ 0).mp b
      exact ne (congrArg grid (Sum.inr.inj g))
    have hz : (∑ i ∈ I, z i).2.2 j (pinKey m,0) = 0 := by
      rw [eq,Prod.snd_add,Prod.snd_add,Pi.add_apply,Pi.add_apply,hx.2,zero_add]
      change ((flag (pinKey m,0) (.inr s) : ℕ) : ZMod _) = 0
      rw [flag_zero.mpr f,Nat.cast_zero]
    exact no_bit_of_zero a hj k.le _ hz i hi ((hasPinBit (a i hi) 0).mpr p)

private theorem rho_add_ne_zero (j : Fin m) (c : Color m) : rho j + tip j c ≠ 0 := by
  intro e
  have t := congrFun e c
  rw [Pi.add_apply,tip_self,Pi.zero_apply] at t
  by_cases h : c = 0
  · subst c
    rw [rho_zero] at t
    have : m+1 = 0 := read_eq (i := (j,.inl 0)) (by omega) (by omega)
      (by rw [Nat.cast_add,Nat.cast_one,Nat.cast_zero]; exact t)
    omega
  · rw [rho_off j h,zero_add] at t
    have : (1:ℕ) = 0 := read_eq (i := (j,.inl c)) (by omega) (by omega)
      (by rw [Nat.cast_one,Nat.cast_zero]; exact t)
    omega

/-- The zero phases eliminate alternatives that omit an axis.
A subbasis must therefore contain a fixed representative of every key. -/
def demand (u : Key m) : Label m :=
  (u.1,fun j => rho j + tip j (u.2 j),0)

theorem demand_key (hm : 2 ≤ m) {u : Key m} (a : Fits I w z)
    (k : #I = m+1) (eq : ∑ i ∈ I, z i = demand u) :
    ∃ i ∈ I, ∃ s : Special m, w i = .inr s ∧ grid s = u := by
  classical
  by_cases h : Full I w
  · obtain ⟨i,hi,y,cy,e,_⟩ := full_extra a h k
    have f := a i hi
    have r := e.symm.trans eq
    rcases hw : w i with l|s <;> rw [hw] at f
    · have b : #{l} < #(univ : Finset (Fin m)) := by
        rw [card_singleton,card_univ,Fintype.card_fin]; omega
      obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card b
      have ht : y.2.1 j + (z i).2.1 j = rho j + tip j (u.2 j) :=
        congrFun (congrArg (fun z : Label m => z.2.1) r) j
      rw [(f.2.2 j (by simpa using hj)).1,add_zero] at ht
      exact (rho_add_notMem j (u.2 j) (ht ▸ cy.2 j)).elim
    · refine ⟨i,hi,s,hw,Prod.ext ?_ ?_⟩
      · have t := congrArg Prod.fst r
        rw [Prod.fst_add,cy.1,zero_add,f.2] at t
        exact t
      · rw [f.2] at r
        exact funext fun j => (rho_private (cy.2 j) (c := (grid s).2 j)
          (d := u.2 j) (congrFun (congrArg (fun z : Label m => z.2.1) r) j)).2
  · obtain ⟨j,hj⟩ := not_full h
    have no := has_no_bits a hj k.le (by rw [eq]; rfl)
    have r := missing_coarse a hj
    rw [eq,filter_eq_empty_iff.mpr no,sum_empty] at r
    exact (rho_add_ne_zero j (u.2 j) r).elim

/-- Every coarse label can be reduced to a core by subtracting
any special term of a suitable key. The phases are unrestricted. -/
theorem choose_key (x : Label m) :
    ∃ u : Key m, ∀ s : Special m, grid s = u → Core (x - label s) := by
  choose y hy c e using fun j => palette_cover j (x.2.1 j)
  refine ⟨(x.1,c),fun s hs => ⟨?_,fun j => ?_⟩⟩
  · change x.1 - (grid s).1 = 0
    rw [hs]
    exact sub_self _
  · change x.2.1 j - tip j ((grid s).2 j) ∈ palette j
    rw [hs,← e j]
    simpa using hy j

end
end RichBasis.Powers
