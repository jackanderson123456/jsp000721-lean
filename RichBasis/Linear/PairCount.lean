import RichBasis.Linear.Progression

/-!
# Pairs with a free dense summand
-/

namespace RichBasis.Linear

set_option maxRecDepth 5000

variable {a m j n w : ℕ}

theorem low {x : ℕ} (h : tag x = 0) (lo : scale j ≤ x) (hi : x < 1100 * scale j) :
    x ∈ A := dense_mem h ⟨j,.inl ⟨lo,by omega,by intro; omega⟩⟩

theorem high {x : ℕ} (h : tag x = 0) (lo : 3020 * scale j ≤ x)
    (hi : x ≤ 5000000 * scale j) : x ∈ A := dense_mem h ⟨j,.inr (.inr ⟨lo,hi⟩)⟩

theorem low_tinted {x : ℕ} (h : tag x = 0) (lo : scale j ≤ x) (hi : x ≤ 1480 * scale j)
    (c : col x ≠ 0) : x ∈ A := dense_mem h ⟨j,.inl ⟨lo,hi,fun _ _ => c⟩⟩

theorem rich_dense (ba : a ∈ A) (hr : pair m = 0)
    (lo : 300 * scale j ≤ m) (hi : m ≤ 4000000 * scale j)
    (ok : m ≤ 2940 * scale j ∨ 3060 * scale j ≤ m ∨ col m ≠ 0) :
    Rich j (a+m) := by
  have sp := scale_min j
  have tg : ∀ x ≤ m, tag x = 0 → tag (m-x) = 0 := fun x hx h =>
    rest hx (by decide) (by rw [h,hr])
  by_cases h : m ≤ 2940 * scale j
  · obtain ⟨b,hb,ne,d⟩ := avoid_colour m
    apply strip (lo := m/2) (hi := m/2+scale j) ba (by decide : 0 < 29) hb (by omega)
    intro x l u tx cx
    have le : x ≤ m := by omega
    refine ⟨low_tinted (j := j) tx (by omega) (by omega) (by rwa [cx]),le,
      low_tinted (j := j) (tg _ le tx) (by omega) (by omega) ?_⟩
    exact no_colour_match le (by rw [cx]; exact Ne.symm d)
  by_cases g : 3060 * scale j ≤ m
  · apply strip (lo := 10*scale j) (hi := 20*scale j) ba
      (by decide : 0 < 29) (by decide : 0 < 13) (by omega)
    intro x l u tx _
    have le : x ≤ m := by omega
    exact ⟨low (j := j) tx (by omega) (by omega),le,
      high (j := j) (tg _ le tx) (by omega) (by omega)⟩
  · have cm := (ok.resolve_left h).resolve_left g
    apply strip (lo := 1790*scale j) (hi := 1810*scale j) ba
      (by decide : 0 < 29) (by decide : 0 < 13) (by omega)
    intro x l u tx cx
    have le : x ≤ m := by omega
    exact ⟨dense_mem tx ⟨j,.inr (.inl ⟨by omega,by omega,cx⟩)⟩,le,
      low_tinted (j := j) (tg _ le tx) (by omega) (by omega)
        (no_colour_match le (by rwa [cx]))⟩

theorem wing_strip (lo : 390 * scale (j+1) ≤ m) (hi : m ≤ 4000000 * scale (j+1)) :
    ∃ l u, 200*l + scale (j+1) ≤ 200*u ∧
      ∀ x, l ≤ x → x ≤ u → Wing x ∧ x ≤ m ∧
        ((scale (j+1) ≤ m-x ∧ m-x < 1100 * scale (j+1)) ∨
        (3020 * scale (j+1) ≤ m-x ∧ m-x ≤ 5000000 * scale (j+1))) := by
  have e := scale_succ j
  have sp := scale_min j
  by_cases b : m ≤ 1080 * scale (j+1) ∨ 3080 * scale (j+1) ≤ m
  · refine ⟨960 * scale j,1040 * scale j,by omega,fun x l u =>
      ⟨⟨j,.inl ⟨l,u⟩⟩,by omega,?_⟩⟩
    omega
  by_cases h : m ≤ 2070 * scale (j+1)
  · exact ⟨1000 * scale (j+1),1002 * scale (j+1),by omega,fun x l u =>
      ⟨⟨j+1,.inl ⟨by omega,by omega⟩⟩,by omega,.inl ⟨by omega,by omega⟩⟩⟩
  · exact ⟨2000 * scale (j+1),2002 * scale (j+1),by omega,fun x l u =>
      ⟨⟨j+1,.inr ⟨by omega,by omega⟩⟩,by omega,.inl ⟨by omega,by omega⟩⟩⟩

theorem rich_wing (ba : a ∈ A) (hr : pair m = w) (hw : w ∈ wings)
    (lo : 390 * scale (j+1) ≤ m) (hi : m ≤ 4000000 * scale (j+1)) :
    Rich (j+1) (a+m) := by
  have data : ∀ i ∈ wings, i < 29 ∧ colour i < 13 := by decide
  obtain ⟨h₁,h₂⟩ := data _ hw
  obtain ⟨l,u,width,h⟩ := wing_strip lo hi
  apply strip ba h₁ h₂ width
  intro x lx ux tx cx
  obtain ⟨wx,le,d⟩ := h x lx ux
  have tg := rest le (by decide : 0 < 29) (by rw [tx,hr,add_zero,Nat.mod_eq_of_lt h₁])
  refine ⟨wing_mem hw tx cx (fun _ => wx),le,?_⟩
  rcases d with d|d
  · exact low tg d.1 d.2
  · exact high tg d.1 d.2

end RichBasis.Linear
