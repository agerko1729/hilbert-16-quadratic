import InletAxis261

/-! The terminal shift cannot reach the aligned saddle direction
    in the presence of nonnegative active trace. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable (a:Sheet)
def firstY:=1-1/a.w
def nextY:=(1-a.u)*(a.v-1)/(a.u*a.v)
def cutModel (t:ℝ):Offset.Raw:=⟨a.q,a.B+t,a.C,a.cutTime t-(a.B+t)*a.firstY,
  -a.C*(2*a.firstY+a.nextY),a.C*a.firstY*(a.firstY+a.nextY),0⟩
namespace Seat
variable {a} (h:a.Seat t)
include h
theorem fst:0<a.firstY:=sub_pos.mpr ((div_lt_one (one_pos.trans h.hi)).mpr h.hi)
theorem snd:0<a.nextY:=div_pos (mul_pos (sub_pos.mpr h.2.1.2.1) (sub_pos.mpr h.2.1.2.2))
  (mul_pos h.2.1.1 (one_pos.trans h.2.1.2.2))
theorem cutBias:a.bias t (a.cutTime t)=1/a.w:=by
  have hj:=h.ratio (a.cutTime t)
  rw [sub_self,mul_zero,zero_div] at hj
  rw [eq_div_iff (one_pos.trans h.hi).ne'];linarith only [hj]
theorem cut_push:Pushes Id2 (Axis.point a.firstY) (a.slide t (a.cutTime t)) (a.cutModel t).make:=by
  apply Binest.push_vel id_pos.ne'
  intro p
  simp only [act_id]
  have hw:=(one_pos.trans h.hi).ne'
  have hu:=h.1.unz.1
  have hv:=h.1.unz.2.1
  ext <;>simp [cutModel,Offset.Raw.make,Axis.point,slide,h.cutBias,vel,hom,firstY,nextY]
  · rw [cutTime,skew_eq]
    unfold C Δ; field_simp;ring
  field_simp;ring
theorem cut_zero:vel (a.slide t (a.cutTime t)) (Axis.point a.nextY)=0:=by
  have he:=h.cut_push.forward (Axis.point a.nextY)
  rw [act_id,act_id] at he
  rw [←he];ext <;>simp [cutModel,Offset.Raw.make,Axis.point,vel,hom];ring
theorem cut_pos:0<(a.cutModel t).d:=by
  have hw:=one_pos.trans h.hi
  have he:(a.cutModel t).d*a.w=a.q*(a.w*(a.v+a.w-2)+a.u*(a.w-a.v)):=by
    unfold cutModel cutTime firstY skew σ B; dsimp;field_simp;ring
  apply pos_of_mul_pos_left _ hw.le;rw [he]
  exact mul_pos h.1.1.1 (add_pos (mul_pos hw (by linarith only [h.2.1.2.2,h.hi]))
    (mul_pos h.2.1.1 (sub_pos.mpr h.1.sorted.2.1)))
theorem hub (s:ℝ) (he:vel (a.slide t s) p=0) (hd:a.drift p<0):
    tr (a.slide t s) p=(a.twin t).traceR s ((a.twin t).saddleRoot s):=by
  let b:=a.twin t
  have hc:=h.push s
  obtain ⟨u,hu⟩:=surj_frame hc p
  rw [hu] at he hd ⊢
  have hv:=(frame_zeros hc u).mp he
  rw [add_zero,chart_drift] at hd
  have hY:0<u.2:=pos_of_mul_neg_right hd
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos h.hp) h.1.1.1) (sub_pos.mpr h.span)).le
  have hc':=b.frame (by norm_num:(1:ℝ)^2=1) (s-b.β)
  let v:Plane:=(u.1+1,u.2)
  have hw:act (Twin.Pair.reflect 1) v+(-1,0)=u:=by ext <;>simp [act,Twin.Pair.reflect,v]
  have hv' :vel (b.form (s-b.β)) v=0:=(frame_zeros hc' v).mp (by rw [hw];exact hv)
  have hx: b.ρ≤v.1:=by
    rw [(b.other h.good hv' (show 0<v.2 from hY).ne').1]
    exact le_add_of_nonneg_right (mul_pos h.inc hY).le
  obtain ⟨k,he⟩:=h.rail.of_active hv' (show 0<v.2 from hY).ne' hx
  have hj:=(hc'.eigenvalues v).1
  rw [hw] at hj
  rw [(hc.eigenvalues _).1]
  change tr (b.atMark 1 (s-b.β)) u=_
  rw [hj,he,k.unique (h.rail.hub s) h.rail]
  rfl
theorem trace_eq:(a.twin t).traceR t ((a.twin t).saddleRoot t)*a.u=a.atTrace a.u t:=by
  have hu:=h.2.1.1
  have he:vel (a.slide t t) (point a.u)=0:=by
    rw [base_slide,a.at_point _ hu.ne',(a.prod_eq _).mpr (by simp [poles]),mul_zero,zero_div];rfl
  have hd:a.drift (point a.u)<0:=by
    have hv:a.drift (point a.u)*a.u=a.q*(1-a.u)*(a.u-a.w):=by unfold drift point;dsimp;field_simp
    exact neg_of_mul_neg_left (hv.trans_lt (mul_neg_of_pos_of_neg (mul_pos h.1.1.1 (sub_pos.mpr h.2.1.2.1))
      (sub_neg.mpr h.1.sorted.2.2))) hu.le
  rw [←h.hub t he hd,base_slide]
  exact a.tr_point _ hu.ne'
theorem ahead_trace (ht:0≤a.atTrace a.u t):0≤(a.twin t).traceR t ((a.twin t).saddleRoot t):=
  nonneg_of_mul_nonneg_left (ht.trans_eq h.trace_eq.symm) h.2.1.1
theorem at_trace (ht:0<a.atTrace a.u t):0<(a.twin t).traceR t ((a.twin t).saddleRoot t):=
  pos_of_mul_pos_left (ht.trans_eq h.trace_eq.symm) h.2.1.1.le
theorem cut_excludes (ht:0≤(a.twin t).traceR (a.cutTime t) ((a.twin t).saddleRoot (a.cutTime t)))
    (hk:(field ((a.twin t).turn (a.cutTime t))).PeriodicOrbit K) (hs:FourCycles.Surrounds K 0):False:=by
  have hp:=h.cut_push
  have ha:=(h.push (a.cutTime t)).comp hp
  have hF:=ha.conjugacy.periodic hk
  have hm:=FourCycles.Conjugacy.surrounds_map ha.conjugacy.map hs
  have he:ha.conjugacy.map 0=Axis.point a.firstY:=by change act _ 0+(act _ 0+_)=_;rw [act_zero,act_zero,zero_add,zero_add]
  rw [he] at hm
  let y:=a.firstY+a.nextY
  have hy:act Id2 (Axis.point a.nextY)+Axis.point a.firstY=Axis.point y:=by rw [act_id];ext<;>simp [Axis.point,y,add_comm]
  have hv:vel (a.cutModel t).make (Axis.point y)=0:=by rw [←hy,hp.forward,h.cut_zero,act_zero]
  have hz:vel (a.cutModel t).make (Axis.point a.firstY)=0:=by ext <;>simp [cutModel,Offset.Raw.make,Axis.point,vel,hom];ring
  have hd:a.drift (Axis.point a.nextY)<0:=by
    unfold drift Axis.point;dsimp
    exact mul_neg_of_pos_of_neg h.1.1.1 (sub_neg.mpr (mul_pos (one_pos.trans h.hi) h.snd))
  have ht':0≤tr (a.cutModel t).make (Axis.point y):=by rw [←hy,(hp.eigenvalues _).1,h.hub _ h.cut_zero hd];exact ht
  exact Axis.empty _ rfl h.fst (lt_add_of_pos_right _ h.snd) hz hv h.cut_pos ht' hF hm
end Seat
end Sheet
end Chambers.Sct.Inlet
