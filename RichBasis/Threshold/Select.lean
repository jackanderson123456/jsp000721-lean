import RichBasis.Threshold.Rate

/-!
# Selecting constraints and recovering one surviving representation
-/

namespace RichBasis.Threshold

open Finset ComplexConjugate
noncomputable section

open scoped Classical

variable {h k p : ℕ} {M : Type} [NeZero p]
namespace Screen

/-- A finite set of targets fits in a sufficiently large modulus. -/
def room (D : Screen h M) (C : Arc h) (F : ℕ → Finset (Tuple h))
    (V : Finset ℕ) (k p : ℕ) : Prop :=
  ∀ n ∈ V, C.L * (D.center n).natAbs < p ∧
    ∀ j : Job h k M, ∀ t : Pattern h k, D.margin C F j t n < p

theorem enough_room [Fintype M] (D : Screen h M) (C : Arc h)
    (F : ℕ → Finset (Tuple h)) (V : Finset ℕ) (k : ℕ) :
    ∃ p > 0, D.room C F V k p := by
  let R := fun n => (univ : Finset (Job h k M)).sup fun j =>
    (univ : Finset (Pattern h k)).sup fun t => D.margin C F j t n
  let w := fun n => C.L * (D.center n).natAbs + R n
  refine ⟨V.sup w + 1,by omega,?_⟩
  intro n hn
  have e : w n ≤ V.sup w := le_sup hn
  change C.L * (D.center n).natAbs + R n ≤ V.sup w at e
  refine ⟨by omega,fun j t => ?_⟩
  have u : D.margin C F j t n ≤ R n := by
    apply le_trans (le_sup (f := fun s => D.margin C F j s n) (mem_univ t))
    exact le_sup (f := fun j => univ.sup fun s => D.margin C F j s n) (mem_univ j)
  omega

variable {D : Screen h M} {C : Arc h} {F : ℕ → Finset (Tuple h)}
  {V : Finset ℕ} {B : ℝ}

theorem can_pick [Fintype M] (hk : 1 ≤ k) (b : 1 ≤ B)
    (sum : ∀ n ∈ V, Sums (F n) n) (avoid : ∀ n ∈ V, n ≠ D.y)
    (r : D.room C F V k p) (th : ∀ n ∈ V, ∀ j : Job h k M, D.Thick C F B n j) :
    (D.scheme C F k p).CanPick B (factor 1 C.L) V := by
  refine ⟨b,factor_ge C.one,fun f n _ => initial D C F f n,
    fun _ _ n hn => D.main_freq C (avoid n hn) (r n hn).1,?_⟩
  intro j U hj f E n hn v
  change D.valid C F U f E n at v
  unfold valid at v
  choose s sub rich works using v
  let L := fun t => D.lostAt C (s t) n j t p
  let P := fun a => a ∈ univ.biUnion L
  have hL (t) : ((L t).card:ℝ) * B * (k:ℝ)^h ≤ p :=
    few_scaled (sum n hn) b (sub t) ((r n hn).2 j t) (th n hn j) (rich t)
  refine ⟨P,?_,fun a => ?_⟩
  · simpa only [P,filter_mem_eq_inter,univ_inter] using joint_rare L b hk hL
  · apply advance hj
    intro t
    exact ⟨s t,sub t,rich t,works t,fun e => le_of_not_gt fun l => e
      (mem_biUnion.mpr ⟨t,mem_univ _,mem_filter.mpr ⟨mem_univ _,l⟩⟩)⟩

variable {f : Job h k M → ZMod p} {E : Finset (Job h k M)} {n H : ℕ}

theorem clean_choice [Fintype M] (small : E.card < H)
    (many : H * overlap h k < (D.scheme C F k p).wins univ f n) :
    ∃ t : Pattern h k,
      ‖wave (f (none,t)) (D.center n) - C.c^h‖ < C.σ ∧
      ∀ j ∈ E, ¬ shares j.2 t := by
  let U := (univ : Finset (Job h k M)).filter fun j =>
    (D.scheme C F k p).reward j ∧ (D.scheme C F k p).good j (f j) n
  let blocked := E.biUnion fun j => univ.filter (shares j.2)
  have bound : blocked.card ≤ H * overlap h k :=
    (card_biUnion_le_card_mul E (fun j => univ.filter (shares j.2)) (overlap h k)
      (fun _ _ => overlap_bound _)).trans (Nat.mul_le_mul_right _ small.le)
  by_contra! bad
  have sub : U ⊆ ({none} : Finset (Kind h M)) ×ˢ blocked := by
    rintro ⟨i,t⟩ h
    obtain ⟨hi,ht⟩ := (mem_filter.mp h).2
    change i = none at hi
    subst i
    obtain ⟨j,hj,he⟩ := bad t ht
    exact mem_product.mpr ⟨mem_singleton.mpr rfl,
      mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_univ _,he⟩⟩⟩
  have b := card_le_card sub
  rw [card_product,card_singleton,one_mul] at b
  exact not_le_of_gt many (b.trans bound)

set_option maxHeartbeats 600000 in
theorem recover [Fintype M] (sum : Sums (F n) n) (ne : (F n).Nonempty)
    (v : D.valid C F univ f E n) {t : Pattern h k}
    (g : ‖wave (f (none,t)) (D.center n) - C.c^h‖ < C.σ)
    (clean : ∀ j ∈ E, ¬ shares j.2 t) :
    ∃ x ∈ F n, ∀ i, D.allowed C f (x i) := by
  obtain ⟨s,sub,hb,hw⟩ := v t
  have hs : s.Nonempty := by
    by_contra! e
    rw [e,card_empty,Nat.cast_zero,mul_zero] at hb
    exact not_le_of_gt (by exact_mod_cast card_pos.mpr ne) hb
  obtain ⟨x,hx⟩ := hs
  have vj (j) : D.view C j t n (f j) x := by
    by_cases e : j ∈ E
    · exact view_vacuous (clean _ e) _ _
    · exact hw x hx j (mem_univ _) e
  refine ⟨x,sub hx,fun i => ⟨(i,t i),?_⟩⟩
  intro j reads_i ge
  by_cases b : chosen j t ∧ i = D.first
  · have ej : j = (none,t) := Prod.ext b.1.1 b.1.2
    subst j
    let T := direct h D.y D.pos
    have near : ‖wave (f (none,t)) (∑ l, T.atValue (x l)) - C.c^h‖ < C.σ := by
      unfold T
      rw [direct_sum,sum x (sub hx)]
      exact g
    have pass (l : Fin h) (hl : l ≠ D.first) :
        ‖wave (f (none,t)) (T.atValue (x l)) - C.c‖ < C.σ :=
      vj (none,t) (Nat.zero_le n) l (selected_positions _ _ _ hl)
    rw [b.2]
    change C.accepts (f (none,t)) (T.atValue (x D.first))
    exact C.complete (f (none,t)) (fun l => T.atValue (x l)) D.first near pass
  · have mem : i ∈ positions D.first j t :=
      mem_filter.mpr ⟨mem_univ _,reads_i,fun cj e => b ⟨cj,e⟩⟩
    exact C.accepts_small _ (vj j (ge.trans (sum.bound (sub hx) i)) i mem)

theorem select [Fintype M] (hk : 1 ≤ k) (b : 1 ≤ B)
    (sum : ∀ n ∈ V, Sums (F n) n) (avoid : ∀ n ∈ V, n ≠ D.y)
    (ne : ∀ n ∈ V, (F n).Nonempty)
    (th : ∀ n ∈ V, ∀ j : Job h k M, D.Thick C F B n j)
    (rare : 2 * (V.card:ℝ) * 2^(Fintype.card (Kind h M)*k^h) < B^H)
    (often : 2 * (V.card:ℝ) * 2^(H*overlap h k) < gain (factor 1 C.L)^(k^h)) :
    ∃ q : ℕ, ∃ _hq : NeZero q, ∃ f : Job h k M → ZMod q, ∀ n ∈ V,
      ∃ x ∈ F n, ∀ i, D.allowed C f (x i) := by
  obtain ⟨q,hq,r⟩ := enough_room D C F V k
  haveI : NeZero q := ⟨hq.ne'⟩
  have ok := can_pick hk b sum avoid r th
  obtain ⟨f,E,h⟩ := ok.select univ H (H*overlap h k)
    (by rwa [card_univ,jobs_card]) (by rwa [main_trials])
  refine ⟨q,by infer_instance,f,fun n hn => ?_⟩
  obtain ⟨v,s,g⟩ := h n hn
  obtain ⟨t,good,clean⟩ := clean_choice s g
  exact recover (sum n hn) (ne n hn) v good clean

end Screen

end
end RichBasis.Threshold
