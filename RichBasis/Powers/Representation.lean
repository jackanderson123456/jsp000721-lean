import RichBasis.Powers.Integers

/-!
# Representations in an arbitrary subbasis

We retain a flag for distinctness so that a single construction
proves the obstruction with and without repetitions. Each representation
is indexed by a finite set, allowing us to remove and replace a summand.
-/

namespace RichBasis.Powers

open Finset
noncomputable section
variable {m : ℕ}
open Filter
variable {ι : Type} {I : Finset ι} {f : ι → ℕ} {w : ι → Row m}
variable {D : Prop} {B C : Set ℕ} {n k : ℕ}

def Gives (D : Prop) (B : Set ℕ) (I : Finset ι) (f : ι → ℕ) (n : ℕ) : Prop :=
  (∀ i ∈ I, f i ∈ B) ∧ ∑ i ∈ I, f i = n ∧ (D → Set.InjOn f I)

def Has (D : Prop) (B : Set ℕ) (k n : ℕ) : Prop :=
  ∃ f : Fin k → ℕ, Gives D B univ f n

def Works (D : Prop) (B : Set ℕ) (k : ℕ) : Prop := ∀ᶠ n in atTop, Has D B k n

def Inside (B : Set ℕ) (m : ℕ) : Prop := ∀ x ∈ B, ∃ w : Row m, Entry w x

theorem inside_pad (h : B ⊆ A m) : Inside (insert 0 B) m := by
  rintro x (rfl|hx)
  · exact ⟨_,pad_entry _⟩
  · exact (h hx).2

theorem inside (h : B ⊆ A m) : Inside B m := fun _ hx => (h hx).2

theorem Gives.mono (a : Gives D B I f n) (h : B ⊆ C) : Gives D C I f n :=
  ⟨fun i hi => h (a.1 i hi),a.2⟩

theorem Has.mono (a : Has D B k n) (h : B ⊆ C) : Has D C k n := by
  obtain ⟨f,hf⟩ := a
  exact ⟨f,hf.mono h⟩

theorem Works.mono (a : Works D B k) (h : B ⊆ C) : Works D C k :=
  Filter.Eventually.mono a fun _ hn => hn.mono h

theorem Gives.read (a : Gives D B I f n) (m : ℕ) :
    ∑ i ∈ I, tag m (f i) = stamp m #I n := by rw [tag_sum,a.2.1]

theorem Has.rows (hb : Inside B m) (h : Has D B k n) :
    ∃ f : Fin k → ℕ, ∃ w : Fin k → Row m, Gives D B univ f n ∧
      (∀ i, Entry (w i) (f i)) ∧ Fits univ w (fun i => tag m (f i)) ∧
      ∑ i, tag m (f i) = stamp m k n := by
  obtain ⟨f,hf⟩ := h
  choose w hw using fun i => hb (f i) (hf.1 i (mem_univ _))
  refine ⟨f,w,hf,hw,fun i _ => (hw i).shape,?_⟩
  rw [hf.read,card_univ,Fintype.card_fin]

theorem Gives.remove [DecidableEq ι] (h : Gives D B I f n) (i : ι) (hi : i ∈ I) :
    Gives D B (I.erase i) f (n - f i) := by
  refine ⟨fun j hj => h.1 j (mem_of_mem_erase hj),?_,fun d => (h.2.2 d).mono
    (show (↑(I.erase i) : Set ι) ⊆ ↑I from fun _ hj => mem_of_mem_erase hj)⟩
  have u := add_sum_erase I f hi
  rw [h.2.1] at u
  omega

theorem Gives.replace [DecidableEq ι] {i : ι} {x y : ℕ}
    (h : Gives D B (I.erase i) f y) (hi : i ∈ I) (hx : x ∈ B)
    (ne : D → ∀ l ∈ I.erase i, f l ≠ x) :
    Gives D B I (fun j => if j = i then x else f j) (y+x) := by
  refine ⟨?_,?_,?_⟩
  · intro l hl
    dsimp only
    split
    · exact hx
    · rename_i hn
      exact h.1 l (mem_erase.mpr ⟨hn,hl⟩)
  · rw [← add_sum_erase _ _ hi, if_pos rfl, sum_congr rfl (g := f)
      (fun l hl => if_neg (mem_erase.mp hl).1),h.2.1,add_comm]
  · intro d j hj l hl e
    dsimp only at e
    by_cases ej : j = i <;> by_cases el : l = i
    · exact ej.trans el.symm
    · rw [if_pos ej,if_neg el] at e
      exact (ne d l (mem_erase.mpr ⟨el,hl⟩) e.symm).elim
    · rw [if_neg ej,if_pos el] at e
      exact (ne d j (mem_erase.mpr ⟨ej,hj⟩) e).elim
    · rw [if_neg ej,if_neg el] at e
      exact h.2.2 d (mem_erase.mpr ⟨ej,hj⟩) (mem_erase.mpr ⟨el,hl⟩) e

theorem Gives.fits (hb : Inside B m) (h : Gives D B I f n) :
    ∃ w : ι → Row m, (∀ i ∈ I, Entry (w i) (f i)) ∧ Fits I w (fun i => tag m (f i)) := by
  classical
  have step (i : ι) : ∃ r : Row m, i ∈ I → Entry r (f i) := by
    by_cases hi : i ∈ I
    · obtain ⟨r,hr⟩ := hb _ (h.1 i hi)
      exact ⟨r,fun _ => hr⟩
    · exact ⟨needle m,fun t => (hi t).elim⟩
  choose w hw using step
  exact ⟨w,hw,fun i hi => (hw i hi).shape⟩

theorem Gives.only_arms (hm : 2 ≤ m) (a : Gives D B I f n)
    (hb : Inside B m) (k : #I = m) (hr : stamp m m n = red m) :
    ∀ i ∈ I, Safe m (f i) := by
  obtain ⟨w,hw,t⟩ := a.fits hb
  have u := a.read m
  rw [k,hr] at u
  have v := full_arms t (red_full hm t k u) k
  intro i hi
  obtain ⟨j,e,q,b⟩ := v i hi
  rw [u] at q b
  have h := hw i hi
  rw [e] at h
  exact h.whereAt q.symm b.symm

end
end RichBasis.Powers
