import RichBasis.Powers.Pins

/-!
# Recovering a representation after a translation

Use m+1 private translations. A failure to use the translating
summand costs an axis. Two failures on the same axis force an
entire packet, giving an explicit, numerically narrow exception.
-/

namespace RichBasis.Powers

open Finset
noncomputable section
variable {m : ℕ}
open Filter
variable {D : Prop} {B : Set ℕ} {n L : ℕ}

def Recovered (D : Prop) (B : Set ℕ) (m n : ℕ) : Prop :=
  ∃ i : Fin (m+1), ∃ f, Gives D B (univ.erase i) f n

def From (D : Prop) (B : Set ℕ) (k L : ℕ) : Prop :=
  ∀ n ≥ L, Has D B k n

theorem translate_guard {c : Fin m → Color m} (hb : Inside B m)
    (w : From D B (m+1) L) (hn : L ≤ n)
    (hx : Core (stamp m m n)) (p : Private (stamp m m n) c)
    (fail : ¬ Recovered D B m n) (r : Fin (m+1)) :
    ∃ j : Fin m, ∃ f : Fin (m+1) → ℕ, ∃ v : Fin (m+1) → Row m,
      (∀ i, Entry (v i) (f i)) ∧ Fits univ v (fun i => tag m (f i)) ∧
      (∑ i, f i = n + anchor (guard c r)) ∧
      (∑ i, tag m (f i) = stamp m m n + post (guard c r)) ∧
      Missing univ v j ∧ ∀ i ∈ univ, v i ≠ .inr (.inl (guard c r)) := by
  obtain ⟨f,v,hf,ev,t,e⟩ := (w (n + anchor (guard c r)) (by omega)).rows hb
  rw [stamp_add,← show tag m (anchor (guard c r)) =
    stamp m 1 (anchor (guard c r)) from rfl,(anchor_spec _).2.2] at e
  have no (i) (_ : i ∈ univ) : v i ≠ .inr (.inl (guard c r)) := by
    intro eq
    have g := ev i
    rw [eq] at g
    have rem := hf.remove i (mem_univ _)
    rw [guard_value g,Nat.add_sub_cancel] at rem
    exact fail ⟨i,f,rem⟩
  have nf : ¬ Full univ v := by
    intro h
    obtain ⟨i,hi,eq⟩ := force_full t h (by simp) hx p (alone_guard c r) e
    exact no i hi eq
  obtain ⟨j,hj⟩ := not_full nf
  exact ⟨j,f,v,ev,t,hf.2.1,e,hj,no⟩

theorem packet_block {f : Fin (m+1) → ℕ} {v : Fin (m+1) → Row m}
    {u : Key m} (p : Packet univ v u)
    (ev : ∀ i, Entry (v i) (f i)) (hf : ∑ i, f i = n + anchor u) :
    Blocked m n := by
  obtain ⟨b,hb,eq,eb⟩ := packet_exhausts p (by simp)
  refine ⟨anchor u,(anchor_spec u).2.1,fun l => f (b l),?_,?_⟩
  · intro l
    have t := ev (b l)
    rw [eb] at t
    exact t.whereAt
  · rw [← eq,sum_image hb.injOn] at hf
    exact hf

theorem recover (hm : 2 ≤ m) (hb : Inside B m)
    (w : From D B (m+1) L) (hn : L ≤ n) (hx : Core (stamp m m n)) :
    Recovered D B m n ∨ (stamp m m n = red m ∧ Blocked m n) := by
  classical
  by_cases h : Recovered D B m n
  · exact .inl h
  obtain ⟨c,p⟩ := private_exists hx
  choose j f v ev t hf e hj no using translate_guard hb w hn hx p h
  have non : ¬Function.Injective j := by
    intro inj
    have u := Fintype.card_le_of_injective j inj
    rw [Fintype.card_fin,Fintype.card_fin] at u
    omega
  unfold Function.Injective at non
  push Not at non
  obtain ⟨r,s,eq,ne⟩ := non
  have miss : Missing univ (v s) (j r) := eq.symm ▸ hj s
  have pack := two_missing (show guard c r ≠ guard c s from fun a => ne (guard_inj c a))
    (t r) (hj r) (by simp) (e r) (t s) miss (by simp) (e s) (no r)
  have sum := packet_result hm pack (t r) (by simp)
  rw [e r] at sum
  exact .inr ⟨add_right_cancel sum,packet_block pack (ev r) (hf r)⟩

/-- Each key occurs in any subbasis. A band can take the place of
an ordinary anchor here, but the pin key can only be a pin. -/
theorem representative (hm : 2 ≤ m) (hb : Inside B m) (w : Works D B (m+1))
    (u : Key m) : ∃ x ∈ B, ∃ s, Entry (.inr s) x ∧ grid s = u := by
  obtain ⟨l,h⟩ := eventually_atTop.mp w
  let z := demand u - m • post (padKey m)
  let t := point z l 0
  have ht : stamp m (m+1) t = demand u := by
    have e : tag m t = z := point_tag _ _ _
    rw [stamp,add_smul,add_comm (m • _),← add_assoc]
    change tag m t + m • post (padKey m) = _
    rw [e]
    exact sub_add_cancel _ _
  obtain ⟨f,v,hf,ev,a,e⟩ := (h t (point_first z l).1.le).rows hb
  rw [ht] at e
  obtain ⟨i,hi,s,es,r⟩ := demand_key hm a (by simp) e
  exact ⟨f i,hf.1 i hi,s,es ▸ ev i,r⟩

end
end RichBasis.Powers
