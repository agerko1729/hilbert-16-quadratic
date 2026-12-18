import RichConvert261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Rich.Vessel
open Chambers.Affine Wheel Flank
variable {v:Well} (w:Vessel v)
def axes := compose (inv w.A) (v.axes v.seed)
def origin := act (inv w.A) v.middle+ -act (inv w.A) v.M
def target := act w.axes (-1,0)+w.origin
variable (h:v.Prime)
include h
theorem direct : 0<determinant w.axes:=by
  have hn:determinant (inv w.A)<0:=by
    apply neg_of_mul_pos_left _ w.mirror.le
    rw [←det_comp,inv_comp _ w.mirror.ne];norm_num [Id2,determinant,wedge]
  rw [axes,det_comp];exact mul_pos_of_neg_of_neg hn (h.toBase.back h.gap)
theorem link : Pushes w.axes w.origin (v.link.form (-v.link.β)) (w.k⁻¹ • w.P.W) := by
  have ht:=TraceWall.frame_scale w.frame.inverse w.k⁻¹
  rw [inv_smul_smul₀ w.clock.ne'] at ht
  rw [v.pin_link]
  exact (h.toBase.sec_pair h.gap).comp ht
theorem base : act w.axes (1,0)+w.origin=0 :=by
  rw [axes,act_comp,origin,←add_assoc,←act_add,h.toBase.ear_base,add_neg_cancel]
theorem dest : act w.A w.target+v.M=v.N:=by
  have hw:v.Wide:=⟨h.pos,h.unit,h.right,h.left,h.lower⟩
  rw [target,axes,act_comp,origin,←add_assoc,←act_add,hw.ear_other,act_add,act_neg,act_inv _ _ w.mirror.ne,act_inv _ _ w.mirror.ne]
  abel
theorem mark : vel w.P.W w.target=0 ∧ 0<det w.P.W w.target ∧ w.target≠0 := by
  have hx:=w.link h
  have hi:(-1:ℝ)^2=1:=by norm_num
  have hk:vel (w.k⁻¹ • w.P.W) w.target=0:=(frame_zeros hx _).mpr (v.link.root hi)
  have hd:0<det (w.k⁻¹ • w.P.W) w.target:=by
    rw [target,(hx.eigenvalues _).2];exact v.link.regular_axis (h.toBase.twin_good _) hi
  rw [smul_det] at hd
  refine ⟨(TraceWall.origin_scale (inv_ne_zero w.clock.ne')).mp hk,pos_of_mul_pos_right hd (sq_nonneg _),?_⟩
  intro he
  have hv:=w.dest h
  rw [he,act_zero,zero_add] at hv
  have hv':=congrArg Prod.snd hv
  simp [Well.M,Well.pole,Well.N] at hv'
  linarith only [hv',inv_pos.mpr h.left]
theorem merit : w.P.first<0 :=
  (sign_push (h.toBase.twin_good _) (inv_pos.mpr w.clock) (w.link h) (w.base h)).mp (h.toBase.focal.mpr h.merit)
theorem positive : 0<w.P.a ∧ 0<w.P.d := by
  have hf:=(w.frame.eigenvalues (1,0))
  rw [w.peg,smul_tr,Node.neg_tr,show tr w.P.W (1,0)=w.P.d by simp [Base.W,SecWeak.other]] at hf
  refine ⟨?_,hf.1 ▸ mul_pos w.clock (neg_pos.mpr h.saddle)⟩
  have hv:=w.link h
  obtain ⟨p,hp⟩:=surj_frame hv (1,0)
  have hz:vel (v.link.form (-v.link.β)) p=0:=(frame_zeros hv p).mp (by
    rw [←hp];exact (TraceWall.origin_scale (inv_ne_zero w.clock.ne')).mpr (SecWeak.other ..).1)
  have hi:=h.toBase.twin_rail h.gap
  have hd:det (v.link.form (-v.link.β)) p<0:=by
    rcases lt_or_gt_of_ne (hi.simple _ p hz) with he|he
    · exact he
    rcases hi.marks hz he with e|e
    · rw [e,w.base h] at hp
      norm_num at hp
    rw [e] at hp
    change (1,0)=w.target at hp
    have hh:=w.peg
    rw [hp,w.dest h] at hh
    have hu:=congrArg Prod.snd hh
    simp [Well.N,Well.pole] at hu
    linarith only [hu,inv_pos.mpr h.left,inv_pos.mpr (zero_lt_one.trans h.right)]
  rw [←(hv.eigenvalues p).2,←hp,smul_det,show det w.P.W (1,0)= -w.P.a from (SecWeak.other ..).2.2] at hd
  exact neg_neg_iff_pos.mp (neg_of_mul_neg_right hd (sq_nonneg _))
end Chambers.Sct.Rich.Vessel