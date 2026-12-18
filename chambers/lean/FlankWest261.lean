import FlankRequired261
import OvalEntry261
open Set
noncomputable section
namespace Chambers.Tests
open Chambers.Affine
open Offset (Raw)
variable {p : Raw} {m n : Plane}
theorem Strong.only_sink (h : Strong p) (hb : p.B<0) (hm : vel p.make m=0) (hy : 0<m.2)
    (ht : tr p.make m≠0) (hn : ¬Narrow (field p.make) m) : tr p.make m<0 := by
  obtain ⟨w⟩ := h.forces_roots hb hm hy ht hn
  have hq := h.q
  have he := h.log
  have ha := h.gap
  have hp := Both.regular w hq he
  have hm' := hm
  rw [←field_eval,spec] at hm'
  have hγ : (chart p).field.trace m=tr p.make m := by rw [←spec,field_trace]
  have hr₀ : 0 < -(chart p).B*w.r := mul_pos (neg_pos.mpr hb) w.hr
  have ht' : w.params.field.trace (w.change.map m) ≠ 0 := by
    rw [w.trace,hγ];exact div_ne_zero ht hr₀.ne'
  have hy' : 0<(w.change.map m).2 := by rw [w.ordinate];exact div_pos hy w.hr
  have hn' : ¬(w.params.field.nest (w.change.map m)).Subsingleton := by
    intro h'
    apply hn
    rw [spec]
    exact Narrow.pull w.change h'
  have hr := (ChamberInputs.one_double_multiple hp hq (Both.strong w ha) hy' ht' hn').2
  have hv := ChamberInputs.Other.nonpos hp (w.change.equilibrium hm') hy'
    (by rcases hr with h|h;exacts [.inr h.2.1.le,.inl h.2.1.le])
  rw [w.trace,hγ,div_le_iff₀ hr₀,zero_mul] at hv
  exact hv.lt_of_ne ht

theorem Strong.only_west (h : Strong p) (he : vel p.make m=0) (hy : 0<m.2)
    (ht : tr p.make m<0) (hn : ¬Narrow (field p.make) m) : p.B<0 := by
  rcases lt_or_gt_of_ne h.mix with hb|hb
  · exact hb
  have u := map_right p
  have hm : vel (right p).make (X m)=0 := by
    rw [←mx_formula,u.forward,Node.neg_vel,he,neg_zero,act_zero]
  have ht' : 0<tr (right p).make (X m) := by rw [right_trace];exact neg_pos.mpr ht
  have hh : ¬Narrow (field (right p).make) (X m) := by
    intro hh
    apply hn
    rw [←mx_formula] at hh
    apply Narrow.unscale (by norm_num : (-1:ℝ) ≠ 0)
    simpa only [neg_one_smul] using Narrow.unpush u hh
  exact (ht'.not_gt (h.mirror.only_sink (neg_neg_of_pos hb) hm hy ht'.ne' hh)).elim

structure Split (p : Raw) (m n : Plane) : Prop where
  q : p.q<0
  gap : p.B^2+4*(1-p.q)*p.C<0
  west : p.B<0
  polar : 0<(1+2*p.q)*p.g
  top : vel p.make m=0
  bot : vel p.make n=0
  high : 0<m.2
  low : n.2<0
  dm : 0<det p.make m
  dn : 0<det p.make n
  sink : tr p.make m<0
  source : 0<tr p.make n
  roots : ∃ w : (chart p).BothRoots,w.s<m.2 ∧ 0<w.params.U

theorem Strong.split (h : Strong p) (hy : 0<m.2) (ht : tr p.make m<0)
    (hn : n≠m) (hz : vel p.make n=0) (hd : 0<det p.make n)
    (he : (sizes p.make m).2=2) : Split p m n := by
  have ho : occupied p.make m := by rw [occupied_iff,he];norm_num
  obtain ⟨hm,hf⟩ := occupied_focus ho
  have hc : ¬Narrow (field p.make) m := by
    intro hc
    have hv : (sizes p.make m).2 ≤ 1 := encard_le_one_iff_subsingleton.mpr hc
    rw [he] at hv;norm_num at hv
  have hb := h.only_west hm hy ht hc
  obtain ⟨w⟩ := h.forces_roots hb hm hy ht.ne hc
  obtain ⟨hq,hl,_,ht',hw,hu⟩ := Both.required w hb h.q h.log h.gap hm hy ht.ne hf hn.symm hz hd hc
  have hg : 0<(1+2*p.q)*p.g := by
    change 0<(1+2*(chart p).q)*(chart p).g
    rw [w.prod];exact mul_pos (mul_pos (neg_pos.mpr hb) w.hr) (w.hr.trans w.hrs)
  exact ⟨hq,h.gap,hb,hg,hm,hz,hy,hl,Binest.det_pos ho,hd,ht,ht',w,hw,hu⟩
end Chambers.Tests