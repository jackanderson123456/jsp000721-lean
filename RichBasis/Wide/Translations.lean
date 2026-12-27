import RichBasis.Wide.Tests

/-!
# Two families detect a common obstruction

Suppose a target n could only be represented using p in B.
An available block at x permits us to translate a core by an
entire guard family. Using an anchor at offset j can be undone
at the same offset j in the block. Thus for each of the two
families an entire packet must occur.
-/

namespace RichBasis.Wide

open Finset Filter Powers
noncomputable section
variable {m : ℕ}

namespace Layout

variable {T : Layout m} {x n : ℕ} {B : Set ℕ} {D : Prop}

variable {p y L : ℕ} {u : Key m} {X : Label m}

structure Stuck (T : Layout m) (D : Prop) (B : Set ℕ) (p n : ℕ) : Prop where
  hb : T.In B
  hp : tag m p = post (pinKey m)
  old : Has D B (m+1) n
  fail : ¬ Has D (B \ {p}) (m+1) n

structure Ready (T : Layout m) (B : Set ℕ) (p : ℕ) (u : Key m) (x : ℕ) : Prop where
  tag : Powers.tag m x = post u
  kept : Block T.d T.K x (B \ {p})

def Sealed (T : Layout m) (y : ℕ) : Prop :=
  ∀ b : Bool, ∃ v : Key m, side v = b ∧ ∃ f : Fin (m+1) → ℕ,
    (∀ l, T.zone (v,l) (f l)) ∧ ∑ l, f l = y + anchor v

theorem Stuck.must {f : Fin (m+1) → ℕ} (s : T.Stuck D B p n)
    (h : Gives D B univ f n) : ∃ i, f i = p := by
  by_contra! nh
  exact s.fail ⟨f,fun i hi => ⟨h.1 i hi,nh i⟩,h.2⟩

theorem Stuck.clean (hm : 2 ≤ m) (s : T.Stuck D B p n)
    (c : Core X) (e : stamp m (m+1) n = X + post u) (a : Clean X) :
    u = pinKey m := by
  by_contra ne
  obtain ⟨f,w,h,ev,t,eq⟩ := rows s.hb s.old
  obtain ⟨i,hi⟩ := s.must h
  have he := preserve_clean t (by simp) c a (s := .inl u) trivial ne (eq.trans e)
  exact he i (mem_univ i) (pin_row_of_tag hm (ev i).shape (hi ▸ s.hp))

theorem Stuck.red (hm : 2 ≤ m) (s : T.Stuck D B p n)
    (e : stamp m (m+1) n = Powers.red m + post (pinKey m)) : T.Red (n-p) := by
  obtain ⟨f,w,h,ev,_,eq⟩ := rows s.hb s.old
  obtain ⟨i,hi⟩ := s.must h
  have he := eq.trans e
  rw [← sum_erase_add _ _ (mem_univ i),hi,s.hp] at he
  have r := red_stripes hm (fun j _ => ev j) (show #(univ.erase i) = m by simp)
    (add_right_cancel he)
  rw [(h.remove i (mem_univ i)).2.1,hi] at r
  exact r.1

theorem Stuck.no_swap (hm : 2 ≤ m) (s : T.Stuck D B p n)
    (c : Core X) (e : stamp m (m+1) n = X + post u) (r : T.Ready B p u x)
    {v : Key m} {f : Fin (m+1) → ℕ} {w : Fin (m+1) → Row m}
    (ev : ∀ i, T.Hit (w i) (f i)) (t : Fits univ w (fun i => tag m (f i)))
    (h : Gives D B univ f (y + anchor v)) (eq : ∑ i, tag m (f i) = X + post v)
    (en : n = y+x)
    {i : Fin (m+1)} (hi : w i = .inr (.inl v))
    {j : ℕ} (hj : j < T.K) (ej : f i = anchor v + T.d*j) : False := by
  let I := univ.erase i
  have k : #I = m := by simp [I]
  have a : Fits I w (fun i => tag m (f i)) := fun _ hl => t _ (mem_of_mem_erase hl)
  have ti := ev i
  rw [hi] at ti
  have et : tag m (f i) = post v := ti.shape.2
  rw [← sum_erase_add _ _ (mem_univ i),et] at eq
  have sx : ∑ l ∈ I, tag m (f l) = X := add_right_cancel eq
  have nc := core_no_pin a k (sx.symm ▸ c)
  have ne (l) (hl : l ∈ I) : tag m (f l) ≠ post (pinKey m) :=
    fun e' => nc l hl (pin_row_of_tag hm (ev l).shape e')
  have distinct (l) (hl : l ∈ I) : f l ≠ x + T.d*j := by
    intro bad
    have codeq : code m (T.d*j) = 0 := by
      rw [ej,tag,stamp,code_add,add_right_comm] at et
      change tag m (anchor v) + code m (T.d*j) = post v at et
      rw [(anchor_spec _).2.2] at et
      exact add_left_cancel (et.trans (add_zero _).symm)
    have lab : tag m (f l) = post u := by
      rw [bad,tag,stamp,code_add,codeq,add_zero]
      exact r.tag
    by_cases full : Full I w
    · obtain ⟨b,hb,_⟩ := full_arms a full k l hl
      have g := ev l
      rw [hb] at g
      exact arm_not_special hm g.shape (.inl u) lab
    obtain ⟨b,hb⟩ := not_full full
    have clean := clean_of_missing a hb k (sx.symm ▸ c)
    rw [sx] at clean
    exact ne l hl (lab.trans (congrArg post (s.clean hm c e clean)))
  have keep : Gives D (B \ {p}) I f (y + anchor v - f i) := by
    refine ⟨fun l hl => ⟨h.1 _ (mem_of_mem_erase hl),?_⟩,(h.remove i (mem_univ i)).2⟩
    intro h'
    exact ne l hl ((congrArg (tag m) (show f l = p from h')).trans s.hp)
  have le : f i ≤ y + anchor v := by
    rw [← h.2.1]
    exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)
  have g := keep.replace (mem_univ i) (r.kept j hj) (fun _ => distinct)
  rw [show y + anchor v - f i + (x + T.d*j) = n by omega] at g
  exact s.fail ⟨_,g⟩

theorem Stuck.family (hm : 2 ≤ m) (s : T.Stuck D B p n)
    (c : Core X) (e : stamp m (m+1) n = X + post u) (r : T.Ready B p u x)
    (basis : From D B (m+1) L) (hy : L ≤ y) (en : n = y+x)
    (b : Bool) : X = Powers.red m ∧ ∃ v : Key m, side v = b ∧ ∃ f : Fin (m+1) → ℕ,
      (∀ l, T.zone (v,l) (f l)) ∧ ∑ l, f l = y + anchor v := by
  obtain ⟨col,pr⟩ := private_exists c
  have ex : stamp m m y = X := by
    rw [en,stamp_add,← show tag m x = stamp m 1 x from rfl,r.tag] at e
    exact add_right_cancel e
  let v := scout b col
  have step (a : Fin (m+1)) :
      ∃ j : Fin m, ∃ f : Fin (m+1) → ℕ, ∃ w : Fin (m+1) → Row m,
        (∀ i, T.Hit (w i) (f i)) ∧ Fits univ w (fun i => tag m (f i)) ∧
        (∑ i, f i = y + anchor (v a)) ∧
        (∑ i, tag m (f i) = X + post (v a)) ∧
        Missing univ w j ∧ ∀ i ∈ univ, w i ≠ .inr (.inl (v a)) := by
    obtain ⟨f,w,hf,ev,t,eq⟩ := rows s.hb (basis (y + anchor (v a)) (by omega))
    rw [stamp_add,← show tag m (anchor (v a)) =
      stamp m 1 (anchor (v a)) from rfl,ex,(anchor_spec _).2.2] at eq
    have no (i) (_ : i ∈ univ) : w i ≠ .inr (.inl (v a)) := by
      intro hi
      have g := ev i
      rw [hi] at g
      obtain ⟨j,hj,ej⟩ := scout_value g
      exact s.no_swap hm c e r ev t hf eq en hi hj ej
    have nf : ¬ Full univ w := by
      intro h
      obtain ⟨i,hi,hw⟩ := force_full t h (by simp) c pr (scout_alone b col a) eq
      exact no i hi hw
    obtain ⟨j,hj⟩ := not_full nf
    exact ⟨j,f,w,ev,t,hf.2.1,eq,hj,no⟩
  choose j f w ev t hf eq hj no using step
  have non : ¬Function.Injective j := by
    intro inj
    have a := Fintype.card_le_of_injective j inj
    rw [Fintype.card_fin,Fintype.card_fin] at a
    omega
  unfold Function.Injective at non
  push Not at non
  obtain ⟨a,d,hj',ne⟩ := non
  have miss : Missing univ (w d) (j a) := hj'.symm ▸ hj d
  have pack := two_missing (show v a ≠ v d from fun he => ne (scout_inj b col he))
    (t a) (hj a) (by simp) (eq a) (t d) miss (by simp) (eq d) (no a)
  have sum := packet_result hm pack (t a) (by simp)
  rw [eq a] at sum
  obtain ⟨g,hg,eg,hb⟩ := packet_exhausts pack (by simp)
  refine ⟨add_right_cancel sum,v a,scout_side _ _ _,fun l => f a (g l),?_,?_⟩
  · intro l
    have h := ev a (g l)
    rw [hb] at h
    exact h.loc.2
  · have q := hf a
    rw [← eg,sum_image hg.injOn] at q
    exact q

theorem Stuck.sealed (hm : 2 ≤ m) (s : T.Stuck D B p n)
    (c : Core X) (e : stamp m (m+1) n = X + post u) (r : T.Ready B p u x)
    (basis : From D B (m+1) L) (large : L+x ≤ n) :
    u = pinKey m ∧ X = Powers.red m ∧ T.Sealed (n-x) := by
  have a := s.family hm c e r basis (y := n-x) (by omega) (by omega)
  have eq := (a false).1
  exact ⟨s.clean hm c e (eq.symm ▸ clean_red m),eq,fun b => (a b).2⟩

end Layout

end
end RichBasis.Wide
