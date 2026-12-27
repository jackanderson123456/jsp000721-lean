import RichBasis.Wide.Zones
import RichBasis.Wide.Middle

/-!
# Counting with a complete packet

The pivot may have any phase except near the peak. The other
entries have phase near zero. Here all h-1 free choices can be
made in intervals of length proportional to n.
-/

namespace RichBasis.Wide

open Finset Filter Powers
noncomputable section
variable {m : ℕ}

open Size
open scoped Classical

namespace World
variable (w : World m)

variable {n a i k q : ℕ} {u : Key m}

def PacketFree (i : ℕ) (u : Key m) (a n : ℕ) : Prop :=
  w.s.D i + w.bias i u < a ∧ a ≤ w.s.D i + w.bias i u + width m n ∧
  Near (turn m) (wave (w.θ i) a) 0 (slit m 1)

theorem packet_free {l : Fin (m+1)} (t : width m n ≤ w.s.V i) (hu : ¬High u)
    (ne : l ≠ 0) (e : tag m a = strip (u,l)) (h : w.PacketFree i u a n) : a ∈ w.A := by
  have lo := h.1
  refine Layout.put_zone hu (by omega) e ⟨i,?_⟩
  rw [ZoneAt,if_neg ne]
  exact ⟨lo.le,h.2.1.trans (Nat.add_le_add_left t _),h.2.2⟩

theorem packet_range (t : width m n ≤ w.s.V i)
    (lo : w.s.N i ≤ n+110*w.s.U i) (hi : n ≤ w.s.N i+13*w.s.U i)
    (al : w.PacketFree i u a n)
    (kl : (m-1)*(w.s.D i+w.bias i u+1) ≤ k)
    (kh : k ≤ (m-1)*(w.s.D i+w.bias i u+width m n)) :
    a+k < n ∧ w.s.D i ≤ (n-a-k)+m*w.bias i u+113*w.s.U i ∧
    (n-a-k)+m*w.bias i u ≤ w.s.D i+14*w.s.U i := by
  have hm := w.P.hm
  have p := w.s.upos i
  have r := al.1
  have q := al.2.1
  have t' : m*width m n ≤ m*w.s.V i := Nat.mul_le_mul_left _ t
  have low : m*(w.s.D i+w.bias i u) ≤ a+k := by
    have e := (Nat.mul_le_mul_left (m-1) (Nat.le_succ (w.s.D i+w.bias i u))).trans kl
    have f := Nat.succ_mul (m-1) (w.s.D i+w.bias i u)
    rw [show (m-1).succ = m by omega] at f
    omega
  have high : a+k ≤ m*(w.s.D i+w.bias i u+width m n) := by
    have f := Nat.succ_mul (m-1) (w.s.D i+w.bias i u+width m n)
    rw [show (m-1).succ = m by omega] at f
    omega
  rw [Nat.mul_add] at low
  rw [Nat.mul_add,Nat.mul_add] at high
  have := Nat.mul_le_mul_left m (w.bias_bound i u)
  have := w.s.ueq i
  have := w.s.deq i
  have := w.s.ug i
  have := w.s.neq i
  omega

theorem packet_finish (t : width m n ≤ w.s.V i)
    (lo : w.s.N i ≤ n+110*w.s.U i) (hi : n ≤ w.s.N i+13*w.s.U i)
    (al : w.PacketFree i u a n)
    (kl : (m-1)*(w.s.D i+w.bias i u+1) ≤ k)
    (kh : k ≤ (m-1)*(w.s.D i+w.bias i u+width m n))
    (kp : Near (turn m) (wave (w.θ i) k) 0 ((m-1:ℕ)*slit m 1))
    (out : ¬ Near (turn m) (w.phase i (n-anchor u)) (peak m) (2/5)) :
    a+k < n ∧ w.ZoneAt i u 0 (n-a-k) := by
  obtain ⟨fk,low,high⟩ := w.packet_range t lo hi al kl kh
  refine ⟨fk,?_⟩
  rw [ZoneAt,if_pos rfl]
  refine ⟨low,high,fun e => out ?_⟩
  have l : anchor u ≤ n := by
    have := anchor_spec u
    have := w.s.large i
    have := w.s.vu i
    have := w.s.un i
    omega
  have s := e.add (al.2.2.add kp)
  have eq : w.phase i (n-a-k)-wave (w.θ i) (anchor u) +
      (wave (w.θ i) a + wave (w.θ i) k) = w.phase i (n-anchor u) := by
    rw [w.phase_sub i (by omega : k ≤ n-a),w.phase_sub i (by omega : a ≤ n),w.phase_sub i l]
    ring
  rw [eq,zero_add,add_zero] at s
  have bound := tsum (m := m) (r := 1) (by norm_num)
  exact s.mono (by linarith [slit_le (show (0:ℝ) ≤ 1 by norm_num) m])

theorem packet_family (hu : ¬High u) (e : stamp m (m+1) n = red m+post u)
    (near : n ≤ 100*(m+1)*w.s.N i) (lo : w.s.N i ≤ n+110*w.s.U i)
    (hi : n ≤ w.s.N i+13*w.s.U i)
    (out : ¬ Near (turn m) (w.phase i (n-anchor u)) (peak m) (2/5))
    (many : w.M*q ≤ width m n) (ta : tag m a = strip (u,Fin.last m))
    (al : w.PacketFree i u a n) : Family w.A m n q a := by
  have t : width m n ≤ w.s.V i := w.s.local_width near
  have hm := w.P.hm
  let r := fun j : Fin m => strip (u,j.castSucc)
  let p : Fin m := ⟨0,by omega⟩
  have ne : Fin.last m ≠ 0 := by
    intro g
    have : m = 0 := congrArg Fin.val g
    omega
  have le : a ≤ n := by
    have := al.2.1
    have := w.bias_bound i u
    have := w.s.gd i
    have := w.s.ug i
    have := w.s.vu i
    have h : 2*w.s.D i ≤ w.s.N i := Nat.mul_le_mul_right _ (by omega : 2 ≤ m+1)
    omega
  have inj : Function.Injective r := by
    intro j k eq
    have h : (u,j.castSucc) = (u,k.castSucc) := strip_inj hm eq
    exact Fin.ext (congrArg (fun x : Bit m => x.2.val) h)
  have sep (j : Fin m) : r j ≠ tag m a := by
    rw [ta]
    intro h
    have hh : (u,j.castSucc) = (u,Fin.last m) := strip_inj hm h
    have t : j.val = m := congrArg (fun x : Bit m => x.2.val) hh
    omega
  have total : ∑ j, r j = stamp m m (n-a) := by
    rw [stamp_sub m m le,e,ta,← packet_sum hm,Fin.sum_univ_castSucc]
    exact (add_sub_cancel_right _ _).symm
  have d : Dense m w.M (w.θ i) (slit m 1) :=
    (w.wide_dense i).mono (div_le_div_of_nonneg_right
      (by linarith [wide_le m]) (by positivity))
  apply count_slots (b := w.s.D i+w.bias i u) (t₀ := 0) hm r p
    (w.packet_free t hu ne ta al) le inj sep total d many
  · intro j hj x l v g h
    have b : j.castSucc ≠ 0 := by
      intro eq
      have h : j.val = 0 := congrArg Fin.val eq
      exact hj (Fin.ext h)
    exact w.packet_free t hu b g ⟨l,v,h⟩
  · intro k kl kh kp
    rw [mul_zero] at kp
    obtain ⟨a',g⟩ := w.packet_finish t lo hi al kl kh kp out
    exact ⟨by omega,fun he => Layout.put_zone hu (by omega) (l := 0) he ⟨i,g⟩⟩

end World

end
end RichBasis.Wide
