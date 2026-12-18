import BinestChart261
import WheelCompareOn261
import WheelNest261
import TestFree261

/-! The closed radial disk of a periodic orbit is suitable
for affine transport even when clocks run backwards. -/
open Set
noncomputable section
namespace Chambers.Binest
open Chambers.Affine Wheel

structure Circle (g : Coeff) (p : Plane) (K : Set Plane) : Prop where
  orbit : (field g).PeriodicOrbit K
  around : FourCycles.Surrounds K p
  zero : vel g p = 0

def Disk (p : Plane) (K : Set Plane) := {q | ∃ v ∈ K, ∃ r ∈ Icc (0:ℝ) 1, q = p+r • (v-p)}

variable {f g : Coeff} {p u q : Plane} {K : Set Plane} {M : Matrix2}

theorem disk_push (hm : Pushes M u f g)
    (hh : act M q+u ∈ Disk (act M p+u) (place M u '' K)) : q ∈ Disk p K := by
  obtain ⟨_,⟨v,hv,rfl⟩,r,hr,he⟩ := hh
  refine ⟨v,hv,r,hr,?_⟩
  have ht : act M q = act M (p+r • (v-p)) := by
    rw [act_add,act_scale,act_sub]
    rw [place,add_sub_add_right_eq_sub] at he
    apply add_right_cancel (b:=u);rw [he];abel
  have := congrArg (act (inv M)) ht
  rwa [inv_act _ _ hm.nonsingular,inv_act _ _ hm.nonsingular] at this

theorem on_disk (h : Guard f K) (hq : q ∈ closure (inner K)) : q ∈ Disk 0 K := by
  rcases h.closure_cases hq with hq|hq
  swap
  · exact ⟨q,hq.1,1,⟨zero_le_one,le_rfl⟩,by simp⟩
  by_cases he : q = 0
  · obtain ⟨r,_,hr,_⟩ := h.covers (1,0) (by simp)
    exact ⟨_,hr,0,⟨le_rfl,zero_le_one⟩,by simp [he]⟩
  obtain ⟨r,hr,hv,_⟩ := h.covers q he
  have ht : 1 < r := lt_of_not_ge fun ht => hq _ ⟨hr.le,ht⟩ hv
  exact ⟨_,hv,r⁻¹,⟨(inv_pos.mpr hr).le,(inv_lt_one_of_one_lt₀ ht).le⟩,by simp [smul_smul,hr.ne']⟩

namespace Circle
variable (h : Circle f p K)
include h

theorem focus : Node.Focus (jac f p) := by
  obtain ⟨v,⟨_,hd⟩,_,he⟩ := FourCycles.periodic_orbit_mark h.orbit
  rw [←he _ ((field_eval _ _).trans h.zero) h.around,field_trace,field_det] at hd
  rwa [Node.Focus,trace_jac,determinant_jac]

theorem push (hm : Pushes M u f g) : Circle g (act M p+u) (place M u '' K) :=
  ⟨hm.conjugacy.periodic h.orbit,FourCycles.Conjugacy.surrounds_map hm.conjugacy.map h.around,
    (frame_zeros hm _).mpr h.zero⟩

theorem rev : Circle (-f) p K := by
  have he := (clockChange f (-1) (by norm_num)).periodic h.orbit
  change (field ((-1:ℝ) • f)).PeriodicOrbit (id '' K) at he
  rw [neg_one_smul,image_id] at he
  exact ⟨he,h.around,by rw [Node.neg_vel,h.zero,neg_zero]⟩

theorem turn (hq : q ∈ K) : 0 < (jac f p).1.2*wedge (q-p) (vel f q) :=
  turns_on_orbit h.orbit h.zero h.around hq

theorem moving (hq : q ∈ K) : vel f q ≠ 0 := by
  intro he
  simpa [he,wedge] using h.turn hq

theorem sole (hq : q ∈ Disk p K) (hv : vel f q = 0) : q = p := by
  obtain ⟨v,hv',r,hr,rfl⟩ := hq
  rcases hr.1.eq_or_lt with he|he
  · rw [←he,zero_smul,add_zero]
  let w := v-p
  have hn : w ≠ 0 := sub_ne_zero.mpr (by intro hh;rw [hh] at hv';exact h.around.1 hv')
  have ht := h.focus.sign hn
  have hu : 0 < (jac f p).1.2*wedge w (vel f v) := h.turn hv'
  have hh : vel f (p+r • w) =
      (1-r^2) • vel f p+(r*(1-r)) • act (jac f p) w+r^2 • vel f v := by
    ext <;> simp [vel,hom,act,jac,w] <;> ring
  change vel f (p+r • w) = 0 at hv
  rw [hh,h.zero,smul_zero,zero_add] at hv
  have ha := congrArg (fun t => (jac f p).1.2*wedge w t) hv
  have hb := mul_nonneg (mul_nonneg he.le (sub_nonneg.mpr hr.2)) ht.le
  have hc := mul_pos (sq_pos_of_pos he) hu
  simp only [wedge,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    Prod.fst_zero,Prod.snd_zero] at ha hb hc
  exfalso;linarith only [ha,hb,hc]

end Circle
end Chambers.Binest
