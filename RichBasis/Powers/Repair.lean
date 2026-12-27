import RichBasis.Powers.Recover

/-!
# Repairing representations after deleting pins

If a recovered core contains only arms, adjoining a special
term preserves distinctness. Otherwise the coarse and phase
constraints imply that the original representation was already
free of pins, unless the key itself was the pin key.
-/

namespace RichBasis.Powers

open Finset
noncomputable section
variable {m : ℕ}
open Filter
variable {D : Prop} {B C : Set ℕ} {n x i L : ℕ}

def Retain (m : ℕ) (B C : Set ℕ) : Prop :=
  ∀ a ∈ B, (∀ j, a ≠ pin m j) → a ∈ C

theorem core_kept {ι : Type} {I : Finset ι} {f : ι → ℕ} (hm : 2 ≤ m)
    (hb : Inside B m) (keep : Retain m B C)
    (h : Gives D B I f n) (k : #I = m) (c : Core (stamp m m n)) :
    Gives D C I f n ∧ ∀ i ∈ I, ∀ j, f i ≠ pin m j := by
  obtain ⟨v,hv,t⟩ := h.fits hb
  have e := h.read m
  rw [k] at e
  have no := core_no_pin t k (e.symm ▸ c)
  have ne : ∀ i ∈ I, ∀ j, f i ≠ pin m j := by
    intro i hi j eq
    exact no i hi (pin_row hm (eq ▸ hv i hi))
  exact ⟨⟨fun i hi => keep _ (h.1 i hi) (ne i hi),h.2⟩,ne⟩

theorem add_pin (hm : 2 ≤ m) (hb : Inside B m) (keep : Retain m B C)
    (h : Recovered D B m n) (c : Core (stamp m m n)) (hp : pin m i ∈ C) :
    Has D C (m+1) (n + pin m i) := by
  obtain ⟨l,f,hf⟩ := h
  obtain ⟨a,ne⟩ := core_kept hm hb keep hf (by simp) c
  exact ⟨_,a.replace (mem_univ l) hp (fun _ j hj => ne j hj i)⟩

theorem add_special (hm : 2 ≤ m) (hb : Inside B m) (keep : Retain m B C)
    {s : Special m} (hx : x ∈ C) (v : Entry (.inr s) x)
    (h : Recovered D B m n) (c : Core (stamp m m n)) :
    Has D C (m+1) (n+x) ∨ Clean (stamp m m n) := by
  obtain ⟨l,f,hf⟩ := h
  obtain ⟨w,_,t⟩ := hf.fits hb
  have k : #(univ.erase l) = m := by simp
  have e := hf.read m
  rw [k] at e
  by_cases a : Full (univ.erase l) w
  · obtain ⟨good,_⟩ := core_kept hm hb keep hf k c
    refine .inl ⟨_,good.replace (mem_univ l) hx (fun _ i hi eq => ?_)⟩
    obtain ⟨j,hj,_⟩ := full_arms t a k i hi
    have b := t i hi
    change Shape (w i) (tag m (f i)) at b
    rw [hj,eq] at b
    exact arm_not_special hm b s v.shape.2
  · obtain ⟨j,hj⟩ := not_full a
    exact .inr (e ▸ clean_of_missing t hj k (e.symm ▸ c))

theorem use_old (hm : 2 ≤ m) (hb : Inside B m) (keep : Retain m B C)
    {s : Special m} (v : Entry (.inr s) x) (ne : grid s ≠ pinKey m)
    (old : Has D B (m+1) (n+x)) (c : Core (stamp m m n)) (a : Clean (stamp m m n)) :
    Has D C (m+1) (n+x) := by
  obtain ⟨f,w,hf,ev,t,e⟩ := old.rows hb
  rw [stamp_add,← show tag m x = stamp m 1 x from rfl,v.shape.2] at e
  have no := preserve_clean t (by simp) c a v.shape.1 ne e
  refine ⟨f,fun i hi => keep _ (hf.1 i hi) (fun j eq => ?_),hf.2⟩
  exact no i hi (pin_row hm (eq ▸ ev i))

theorem repair_special (hm : 2 ≤ m) (hb : Inside B m) (keep : Retain m B C)
    (w : From D B (m+1) L) (hn : L ≤ n) {s : Special m} (hx : x ∈ C)
    (v : Entry (.inr s) x) (ne : grid s ≠ pinKey m) (c : Core (stamp m m n)) :
    Has D C (m+1) (n+x) := by
  have old := use_old hm hb keep v ne (w (n+x) (by omega)) c
  rcases recover hm hb w hn c with h|⟨e,_⟩
  · exact (add_special hm hb keep hx v h c).elim id old
  · exact old (by rw [e]; exact clean_red _)


theorem repair_pin {p : ℕ} (hm : 2 ≤ m) (hb : Inside B m) (keep : Retain m B C)
    (w : From D B (m+1) L) (win : Window m i n) (big : L ≤ scale m i)
    (small : pin m p ≤ scale m i) (hp : pin m p ∈ C) (hi : pin m i ∈ C)
    (c : Core (stamp m m (n - pin m p))) : Has D C (m+1) n := by
  have lo := win.1
  have le : pin m p ≤ n := by omega
  rcases recover hm hb w (n := n - pin m p) (by omega) c with h|⟨_,bad⟩
  · have t := add_pin hm hb keep h c hp
    rwa [Nat.sub_add_cancel le] at t
  · obtain ⟨hu,unblock⟩ := escape win small bad
    have := scale_pos m i
    have he : pin m i ≤ n := by omega
    have c' : Core (stamp m m (n - pin m i)) := by
      rw [stamp_sub _ _ le,pin_tag] at c
      rwa [stamp_sub _ _ he,pin_tag]
    have h := (recover hm hb w (by omega) c').resolve_right (fun e => unblock e.2)
    have t := add_pin hm hb keep h c' hi
    rwa [Nat.sub_add_cancel he] at t

theorem kept_representative (hm : 2 ≤ m) (hb : Inside B m) (keep : Retain m B C)
    (w : Works D B (m+1)) (late : ∀ᶠ j in atTop, pin m j ∈ C)
    (u : Key m) : ∃ x ∈ C, ∃ s, Entry (.inr s) x ∧ grid s = u := by
  by_cases hu : u = pinKey m
  · obtain ⟨j,hj⟩ := late.exists
    exact ⟨_,hj,.inl (pinKey m),pin_entry m j,hu.symm⟩
  · obtain ⟨a,ha,s,v,e⟩ := representative hm hb w u
    have stay : a ∈ C := by
      refine keep a ha (fun j h => ?_)
      have he : (.inr s : Row m) = needle m := pin_row hm (h ▸ v)
      exact hu (e.symm.trans (congrArg grid (Sum.inr.inj he)))
    exact ⟨a,stay,s,v,e⟩

/-- Retaining all non-pin terms and a tail of the pins is sufficient
in every subbasis, with the original distinctness convention. -/
theorem repair (hm : 2 ≤ m) (hb : Inside B m) (keep : Retain m B C)
    (w : Works D B (m+1)) (late : ∀ᶠ j in atTop, pin m j ∈ C) :
    Works D C (m+1) := by
  classical
  choose a ha s v gridEq using kept_representative hm hb keep w late
  obtain ⟨L,wL⟩ := eventually_atTop.mp w
  obtain ⟨J,jJ⟩ := eventually_atTop.mp late
  let top := L + J + ∑ u : Key m, a u
  apply (windows m top).mono
  rintro n ⟨i,hi,win⟩
  obtain ⟨u,hu⟩ := choose_key (stamp m (m+1) n)
  have le : a u ≤ ∑ u : Key m, a u :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ u)
  have big := scale_large m i
  have lo := win.1
  unfold top at hi
  have hl : a u ≤ n := by omega
  have c : Core (stamp m m (n - a u)) := by
    rw [stamp_sub _ _ hl,(v u).shape.2]
    exact hu (s u) (gridEq u)
  by_cases hp : grid (s u) = pinKey m
  · have t := v u
    rw [get_anchor (alone_pin m) hp] at t
    obtain ⟨p,ep⟩ := pin_value t
    rw [ep] at c
    exact repair_pin hm hb keep wL win (by omega) (by omega) (ep ▸ ha u) (jJ _ (by omega)) c
  · have t := repair_special hm hb keep wL (by omega) (ha u) (v u) hp c
    rwa [Nat.sub_add_cancel hl] at t

end
end RichBasis.Powers
