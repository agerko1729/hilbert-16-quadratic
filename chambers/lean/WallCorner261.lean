import WallLift261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold.Wall.Params
open Chambers.Affine
variable {p:Params} {z:ℝ} {x:Plane}
theorem Track.room_corner (h:Track p):p.room z (1,0):=⟨by simp,Rich.den_peg h.height⟩
theorem creact (P E:Base) (V:Plane→Plane) (hs:ContDiffAt ℝ 1 V x):
    ContinuousAt (Cut.reaction P V (Cut.stage E)) x:=by
  change ContinuousAt (fun y=>Cut.reaction P V (Cut.stage E) y) x
  simp only [Cut.stage_reaction]
  have ht:Continuous (vel P.W):=by unfold vel hom;fun_prop
  have hv:=hs.continuousAt
  refine ContinuousAt.add ?_ ((hs.continuousAt_fderiv one_ne_zero).clm_apply ht.continuousAt)
  unfold Cut.changeAt Lyap.homD vel hom;fun_prop
theorem room.cont (h:p.room z x):ContinuousAt (p.effect z (p.vector z)) x:=
  creact (p.base z) (p.dpoint z) (p.vector z) h.smooth
theorem Track.corner_line (h:Track p) (a b:ℝ):
    p.cost*(p.base z).a*(b*(p.vector z (1,0)).1-a*(p.vector z (1,0)).2)=
      p.strength*(p.m*b-a)*(1-p.foot):=by
  let P:=p.base z
  let x:ℝ→Plane:=fun t=>(1+t*a,t*b)
  let L:ℝ→Plane:=fun t=>(-b*Glide.I P (x t),(1+t*a)*(P.d*b-a)-P.b*t*b^2)
  let r:=fun t=>1+t*(a-p.m*b)
  let H:=fun t=>p.cost*wedge (p.effect z (p.vector z) (x t)) (L t)
  let G:=fun t=>p.strength*(r t)^2*(p.m*b-a)*(r t-p.foot)
  have zero:x 0=(1,0):=by simp [x]
  have cv:Continuous x:=by unfold x;fun_prop
  have ht:ContinuousAt (fun t=>p.effect z (p.vector z) (x t)) 0:=
    (h.room_corner (z:=z)).cont.comp_of_eq cv.continuousAt zero
  have cL:ContinuousAt L 0:=by unfold L Glide.I;fun_prop
  have hc:ContinuousAt H 0:=continuousAt_const.mul ((ht.fst.mul cL.snd).sub (ht.snd.mul cL.fst))
  have hg:Continuous G:=by unfold G r;fun_prop
  have hw:Tendsto x (𝓝[>] (0:ℝ)) (𝓝 (1,0)):=zero ▸ (cv.tendsto 0).mono_left nhdsWithin_le_nhds
  have he:H=ᶠ[𝓝[>] (0:ℝ)] G:=by
    filter_upwards [self_mem_nhdsWithin,hw.eventually (h.room_corner (z:=z)).near] with t ht hx
    apply mul_left_cancel₀ (show t≠0 from (show 0<t from ht).ne')
    have hr:Rich.Z p.m (x t)=r t:=by unfold Rich.Z r x;ring
    have hu:vel (p.base z).W (x t)=t • L t:=by
      rw [Glide.force];ext <;>simp [Glide.F,L,P,Glide.Q,Glide.T,x] <;>ring
    have hh:=h.lift_bill hx
    rw [hu,h.pay_frame,hr] at hh
    have hn:1-r t=t*(p.m*b-a):=by unfold r;ring
    rw [hn] at hh
    unfold H G wedge at *
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hh
    linear_combination hh
  have hh:H 0=G 0:=tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds)
    (((hg.tendsto 0).mono_left nhdsWithin_le_nhds).congr' he.symm)
  unfold H G L r at hh
  rw [zero,effect,Cut.peg_reaction] at hh
  simp [Glide.I,wedge,Cut.corner,P] at hh
  linear_combination hh
theorem Track.vertical (h:Track p) (hs:p.num<0):Cut.vertical (p.base z) (p.vector z (1,0)):=by
  have ht:=h.corner_line (z:=z) (-1) 0
  have hp:=mul_pos h.toCore.toSeed.cost_pos (h.height (z:=z))
  have hv:0<(p.vector z (1,0)).2:=by
    simp at ht
    exact pos_of_mul_pos_right (ht.symm ▸ mul_pos (h.strength_pos hs) (sub_pos.mpr (h.toCore.foot_neg.trans zero_lt_one))) hp.le
  have hh:=h.corner_line (z:=z) p.m 1
  simp only [one_mul,mul_one,sub_self,mul_zero,zero_mul] at hh
  have he:=sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hp.ne')
  unfold Cut.vertical;rw [he]
  exact ⟨hv,mul_lt_mul_of_pos_right h.between.1 hv,mul_lt_mul_of_pos_right h.between.2 hv⟩
end Chambers.Sct.Hold.Wall.Params