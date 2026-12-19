import SkiesCoastShear261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast
open Chambers.Affine Trine Chart Wheel
variable {w:Data} {t:ℝ} {f:Coeff} {m:Plane}
theorem forced_mem (hu:f∈U) (he:vel f m=0) (hc:(sizes f m).2≠0):Tests.Forced f m:=by
  have hh:=(Capture.upper _ hu).mark hu he
  have hv:Continuous (fun g:Coeff=>(g,m)):=by fun_prop
  filter_upwards [(hv.tendsto f).eventually hh] with g hg he
  obtain ⟨G,hG,_,hs⟩:=occupied_iff.mpr ((congrArg Prod.snd (hg he)).trans_ne hc)
  exact ⟨G,hG.1,hs⟩
theorem force_shift (he:Tests.Forced (Tilt.move f t) m) (hs:SimpleZeros f) (hi:¬badInfinity f)
    (hm:0<det f m) (hh:0<handed (Tilt.move f t) m*t) (ht:0<tr (Tilt.move f t) m*tr f m):Tests.Forced f m:=by
  have hu:Continuous (fun g:Coeff=>Tilt.move g t):=SaddleForm.left_cont continuous_id continuous_const
  have ha:Continuous (fun g:Coeff=>handed g m*t):=by unfold handed tr jac;fun_prop
  have hc:Continuous (fun g:Coeff=>tr g m):=by unfold tr;fun_prop
  have hd:Continuous (fun g:Coeff=>det g m):=by unfold det;fun_prop
  filter_upwards [(hu.tendsto f).eventually he,Zeros.simple_persists (leading_of_good_infinity hi) hs,
    good_infinity_persists hi,hd.continuousAt.eventually_const_lt hm,
    (ha.comp hu).continuousAt.eventually_const_lt hh,((hc.comp hu).mul hc).continuousAt.eventually_const_lt ht]
    with g he hs hi hm hh ht hz
  have hv:=Tilt.fixed g t
  have hb:=hv.symm.subset hz
  have hp:Tests.Present (field g) m:=by
    apply Binest.carry (.inr (he hb)) hb ht hz hm hs hi
    intro K hK q hq
    refine ⟨fun he=>hK.sole hq (hv.symm.subset he),?_⟩
    rw [vel,vel,Tilt.sign,←mul_assoc];exact mul_nonneg hh.le (sq_nonneg _)
  exact hp.resolve_left (by rw [field_trace];exact right_ne_zero_of_mul ht.ne')
theorem forced_toward (h:w.Roots) (hg:w.f∈U) (hc:(sizes w.f w.q).2≠0)
    (hs:0<t*rate w) (ht:0<(rate w-t)*rate w):Tests.Forced (atRate w t).f w.q:=by
  have hh:Tilt.move (atRate w t).f (rate w-t)=w.f:=by
    rw [←(at_roots h t).tilt,show (atRate w t).skew (rate w-t)=atRate (atRate w t) (rate w) by change _=(atRate w t).skew (rate w-rate (atRate w t));rw [rt],reset,rt_self]
  have ha:=at_roots h t
  apply force_shift (m:=w.q) (t:=rate w-t) (by rw [hh];exact forced_mem hg h.zn.2.1 hc)
    ha.regular_roots ha.chart.infty.1 ha.marked.2.1.2
  · rw [hh,handed,Tilt.hand h.chart.1]
    have hv:0<(rate w-t)*tr w.f w.q:=by
      apply pos_of_mul_pos_left _ h.hC.le
      rwa [mul_assoc,mul_comm (tr _ _),h.tq]
    linarith only [mul_pos hv (center_level h)]
  rw [hh]
  apply pos_of_mul_pos_left _ (sq_nonneg w.C)
  rw [show tr w.f w.q*tr (atRate w t).f w.q*w.C^2=w.C*tr (atRate w t).f w.q*(w.C*tr w.f w.q) by ring,h.tq,at_rate h]
  exact hs
end Chambers.Skies.Median.Coast