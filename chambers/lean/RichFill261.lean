import RichAlignFrame261
import BendDecode261
open Set
noncomputable section
namespace Chambers.Sct.Rich.Vessel
open Chambers.Affine Wheel Flank
variable {v:Well} (u:Vessel v) (h:v.Prime)
include h
theorem other (p:Plane) (he:vel u.P.W p=0) (hn:p.2≠0) : 1+u.r^2<L u.P u.r*Z u.r p := by
  have hv:= (frame_zeros u.frame p).mpr he
  have hz:vel (v.F v.seed) (u.map p)=0:=by
    rw [←neg_eq_zero,←Node.neg_vel]
    exact (TraceWall.origin_scale u.clock.ne').mp hv
  have unique (q:Plane) (hq:u.map p=u.map q) : p=q:=by
    have he:=congrArg (act (inv u.A)) (add_right_cancel hq)
    simpa [inv_act _ _ u.mirror.ne] using he
  have hg:(u.map p).2<0:=by
    rcases h.toBase.list hz with e|e|e|e
    · have he:=unique 0 (by rw [e,map,act_zero,zero_add])
      exact (hn (congrArg Prod.snd he)).elim
    · have he:=unique (1,0) (e.trans u.peg.symm)
      exact (hn (congrArg Prod.snd he)).elim
    · rw [e];exact inv_lt_zero.mpr (neg_neg_of_pos h.left)
    rw [e];exact inv_lt_zero.mpr (neg_neg_of_pos (h.left.trans h.lower))
  linarith only [u.relation h p,mul_neg_of_pos_of_neg (show 0<1+u.r^2 by positivity) hg]
theorem two : 0<D u.P:=by
  obtain ⟨he,hd,hn⟩:=u.mark h
  have hj:u.target.2≠0:=by
    intro e
    rw [(axis_zero he e).resolve_left hn,show det u.P.W (1,0)= -u.P.a from (SecWeak.other ..).2.2] at hd
    exact hd.not_ge (neg_nonpos.mpr (u.positive h).1.le)
  obtain ⟨j,hj,hk,hu⟩:=locate he hj
  rw [hu,pole_sign hk hj] at hd
  have e:2*u.P.a*j-u.P.h≠0:=by intro hh;rw [hh,zero_div] at hd;exact lt_irrefl _ hd
  have hf:D u.P=(2*u.P.a*j-u.P.h)^2:=by unfold D;unfold R at hj;linear_combination -4*u.P.a*hj
  rw [hf];exact sq_pos_of_ne_zero e
theorem gap : 0<surplus u.P u.r:=by
  by_contra! hv
  let t:= m u.P u.r+Real.sqrt (-surplus u.P u.r)
  have ht:(t-m u.P u.r)^2+surplus u.P u.r=0:=by
    rw [show t-m u.P u.r= Real.sqrt (-surplus u.P u.r) by unfold t;ring,Real.sq_sqrt (neg_nonneg.mpr hv)]
    ring
  have he:=u.frame.angular (t,1)
  rw [cubic_ang,split u.P u.r t (u.root h),ht,mul_zero,neg_zero,mul_zero,smul_ang] at he
  have hw:v.Wide:=⟨h.pos,h.unit,h.right,h.left,h.lower⟩
  have hg:=hw.axis h.gap ((mul_eq_zero.mp he).resolve_left u.clock.ne')
  have hf:=congrArg Prod.snd (u.line h)
  have hu:t=u.r:=by
    simp [act] at hg hf
    apply mul_left_cancel₀ (u.incline h).ne;linarith only [hg,hf]
  rw [hu,derivative] at ht;linarith only [ht,u.width h,(u.boundary h).1]
end Chambers.Sct.Rich.Vessel