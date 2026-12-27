import RichBasis.Rising.Layout

/-!
# The test label forces exactly one high anchor
-/

namespace RichBasis.Rising

open Finset Filter Powers
open Wide hiding World Layout Plan Block
open Wide.Size
open scoped Classical
noncomputable section
variable {m : ℕ}


namespace Layout

variable {T : Layout m} {x n : ℕ} {B : Set ℕ} {D : Prop}

def Red (T : Layout m) (y : ℕ) : Prop :=
  ∃ f : Fin m → ℕ, ∑ j, f j = y ∧ ∀ j, T.stripe j (f j)

theorem require_high {u : Key m} (hu : High u)
    {w : Fin (m+1) → Row m} {f : Fin (m+1) → ℕ}
    (ev : ∀ i, T.Hit (w i) (f i)) (a : Fits univ w (fun i => tag m (f i)))
    (eq : ∑ i, tag m (f i) = red m + post u) :
    ∃ i, w i = .inr (.inl u) := by
  by_cases h : Full univ w
  · obtain ⟨i,hi,y,cy,e,_⟩ := full_extra a h (by simp)
    have t := ev i
    have he := e.symm.trans eq
    refine ⟨i,?_⟩
    rcases hw : w i with j|s <;> rw [hw] at t
    · have b := congrArg Prod.fst he
      rw [Prod.fst_add,Prod.fst_add,cy.1,(core_red m).1,zero_add,zero_add,t.shape.1] at b
      have b' : u.1.2 = 0 := congrArg Prod.snd b.symm
      rw [High,level,b',ZMod.val_zero] at hu
      omega
    · rw [t.shape.2] at he
      have g := private_key (core_red m) (clean_private (clean_red m) _) cy he
      rcases s with v|⟨v,l⟩
      · exact congrArg (fun r : Key m => (.inr (.inl r) : Row m)) g
      · exact (strip_low (u := v) t.loc.1 l (g.symm ▸ hu)).elim
  obtain ⟨j,hj⟩ := not_full h
  have t := missing_tally a hj (u,0)
  rw [eq,Prod.snd_add,Prod.snd_add,Pi.add_apply,Pi.add_apply,post_same] at t
  have p : 0 < tally univ w (u,0) := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero] at t
    have u : (1:ℕ) = 0 := read_eq (i := (j,.inr (u,0))) (by omega) (by omega)
      (by rw [Nat.cast_one,Nat.cast_zero]; simpa [red] using t)
    omega
  obtain ⟨i,_,hb⟩ := tally_pos.mp p
  have v := ev i
  refine ⟨i,?_⟩
  rcases hw : w i with k|r|b <;> rw [hw] at hb v
  · exact hb.elim
  · exact congrArg (fun s : Key m => (.inr (.inl s) : Row m)) (Eq.symm hb)
  · have bt : (u,0) = b := hb
    subst b
    exact (v.loc.1 hu).elim

theorem red_stripes (hm : 2 ≤ m) {ι : Type} [DecidableEq ι]
    {I : Finset ι} {w : ι → Row m} {f : ι → ℕ}
    (ev : ∀ i ∈ I, T.Hit (w i) (f i)) (k : #I = m)
    (eq : ∑ i ∈ I, tag m (f i) = red m) :
    T.Red (∑ i ∈ I, f i) ∧ ∀ i ∈ I, f i ≠ 0 := by
  have t : Fits I w (fun i => tag m (f i)) := fun i hi => (ev i hi).shape
  have h := red_full hm t k eq
  obtain ⟨g,inj,sub,hw,hf⟩ := all_arms t h
  have e : univ.image g = I := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin,k])
  have p : ∑ j, tag m (f (g j)) = red m := by
    rw [← e,sum_image inj.injOn] at eq
    exact eq
  constructor
  · refine ⟨fun j => f (g j),by rw [← sum_image inj.injOn,e],fun j => ?_⟩
    have a := ev (g j) (sub (mem_image_of_mem g (mem_univ j)))
    rw [hw] at a
    obtain ⟨b,c⟩ := (arm_sum hf).2 j
    rw [p] at b c
    exact a.loc b.symm c.symm
  · intro i hi he
    obtain ⟨j,hj,_⟩ := full_arms t h k i hi
    have a := ev i hi
    rw [hj,he] at a
    exact arm_not_special hm a.shape (.inl (padKey m)) (tag_zero m)

theorem read_test (hm : 2 ≤ m) {u : Key m} (hu : High u)
    (e : stamp m (m+1) n = red m + post u) (hb : T.In B)
    {f : Fin (m+1) → ℕ} (hf : Gives D B univ f n) :
    (∃ x ∈ B, T.heavy u x ∧ x ≤ n ∧ T.Red (n-x)) ∧ ∀ i, f i ≠ 0 := by
  choose w ev using fun i => hb _ (hf.1 i (mem_univ _))
  have a : Fits univ w (fun i => tag m (f i)) := fun i _ => (ev i).shape
  have eq := hf.read m
  rw [card_univ,Fintype.card_fin,e] at eq
  obtain ⟨i,hi⟩ := require_high hu ev a eq
  have t := ev i
  rw [hi] at t
  have q : tag m (f i) = post u := t.shape.2
  rw [← sum_erase_add _ _ (mem_univ i),q] at eq
  have k : #(univ.erase i) = m := by simp
  have s := red_stripes hm (fun j _ => ev j) k (add_right_cancel eq)
  rw [(hf.remove i (mem_univ i)).2.1] at s
  have le : f i ≤ n := by
    rw [← hf.2.1]
    exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)
  refine ⟨⟨f i,hf.1 _ (mem_univ _),t.loc.1 hu,le,s.1⟩,fun j hj => ?_⟩
  by_cases h : j = i
  · subst j
    rw [hj,tag_zero] at q
    have g := private_key (core_red m) (clean_private (clean_red m) u.2)
      (s := .inl (padKey m)) (core_red m) (congrArg (red m + ·) q)
    exact high_neq_pad hu g.symm
  · exact s.2 _ (mem_erase.mpr ⟨h,mem_univ j⟩) hj

theorem least (hm : 2 ≤ m)
    (tests : ∀ L, ∃ n ≥ L, ∃ u : Key m, High u ∧ stamp m (m+1) n = red m + post u)
    (T : Layout m) : ¬ Basis T.set m := by
  intro h
  obtain ⟨N,hN⟩ := eventually_atTop.mp (padded_iff.mp h)
  obtain ⟨n,hn,u,hu,e⟩ := tests N
  obtain ⟨f,hf⟩ := hN n hn
  let F : Fin (m+1) → ℕ := Fin.cons 0 f
  have g : Gives False (insert 0 T.set) univ F n := by
    refine ⟨?_,?_,False.elim⟩
    · intro i _
      cases i using Fin.cases with
      | zero => exact Set.mem_insert _ _
      | succ i => simpa [F] using hf.1 i (mem_univ _)
    · rw [Fin.sum_univ_succ]
      simpa [F] using hf.2.1
  exact (read_test hm hu e (in_pad Set.Subset.rfl) g).2 0 rfl

end Layout

end
end RichBasis.Rising
