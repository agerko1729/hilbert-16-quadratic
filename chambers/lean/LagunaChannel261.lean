import LagunaMargin261
import Duplex261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Laguna
open Node.Elliptic (Trap)
open Lagoon (Uniform Port)
open Fence.Crowd (Only)
def beta (f:Coeff):=(Sct.data (Chart.process f)).β
def theta (f:Coeff):=(Sct.data (Chart.process f)).θ
def room (f:Coeff):=slack (Sct.data (Chart.process f))
structure Top (f:Coeff):Prop extends Face f where
  B:0<(project f).B
  focus:(tr f 0)^2<4*det f 0
namespace Top
variable (h:Top f)
include h
theorem nearby:∀ᶠ g in 𝓝 f,g 9=0 → Top g:=by
  have hc:ContinuousAt (fun f=>(project f).B) f:=(continuous_apply 4).continuousAt.comp h.toFace.process
  have ht:Continuous (fun g:Coeff=>(tr g 0)^2):=by unfold tr;fun_prop
  have hd:Continuous (fun g:Coeff=>4*det g 0):=by unfold det;fun_prop
  filter_upwards [h.toFace.near,hc.eventually_const_lt h.B,ht.continuousAt.eventually_lt hd.continuousAt h.focus] with g hg hb hd he
  exact ⟨hg he,hb,hd⟩
theorem continuity:ContinuousAt beta f ∧ ContinuousAt theta f ∧ ContinuousAt room f:=by
  obtain ⟨w⟩:=h.positive.pos_roots h.B
  obtain ⟨ha,hb,hc⟩:=cdata (f:=Chart.process f) (by rw [back_data h.B w];exact h.positive.indefinite w)
    h.B (by rw [(speeds h.B w).2];exact w.hs)
  exact ⟨ha.comp h.toFace.process,hb.comp h.toFace.process,hc.comp h.toFace.process⟩
theorem upper (he:vel f 0=0):
    (project f).field.eval (Chart.offset f)=0 ∧ (project f).field.trace (Chart.offset f)=tr f 0:=by
  have hp:=h.toFace.pushes
  rw [←h.toFace.spec,field_eval,field_trace]
  have hv:=hp.forward 0
  have ht:=(hp.eigenvalues 0).1
  simp only [act_zero,zero_add,he] at hv ht
  exact ⟨hv,ht⟩
theorem inside (he:vel f 0=0)
    (hn:∀m:Plane,(project f).field.eval m=0 → m.2<0 → ¬Tests.Present (project f).field m):Only f 0:=by
  intro p hp
  by_contra hh
  let y:=act (Chart.shear f) p+Chart.offset f
  have ha:=hp.push h.toFace.pushes
  have ht:Chart.offset f∈(field (Chart.process f)).good:=by
    have hk:=h.toFace.pushes.eigenvalues 0
    simp only [act_zero,zero_add] at hk
    refine ⟨by rw [h.toFace.spec];exact (h.upper he).1,?_⟩
    rw [field_trace,field_det,hk.1,hk.2];exact h.focus
  have hy:Chart.offset f≠y:=by
    have hk:=h.toFace.pushes.conjugacy.map.injective.ne (Ne.symm hh)
    change act (Chart.shear f) 0+Chart.offset f≠y at hk
    simpa only [act_zero,zero_add] using hk
  have hv:=FourCycles.good_opposite ht (Duplex.good ha) hy
  rw [h.toFace.spec] at hv
  have hz:y.2<0:=by
    apply neg_of_mul_neg_right _ h.height.le
    simpa [FourCycles.Perko.Chart.field,FourCycles.Poly.dx,y,Chart.offset] using hv
  apply hn y _ hz
  · rw [←h.toFace.spec];exact ha.showUp
  rw [←h.toFace.spec,field_eval];exact ha.zero
theorem large (he:vel f 0=0) (ht:0<tr f 0) (hh:Tests.Forced f 0):theta f<beta f ∧ Only f 0:=by
  obtain ⟨K,hK,hs⟩:=hh.self_of_nhds he
  have ha:Tests.Present (project f).field (Chart.offset f):=by
    rw [←h.toFace.spec]
    simpa only [act_zero,zero_add] using present_push h.toFace.pushes (show Tests.Present (field f) 0 from .inr ⟨K,hK,hs⟩)
  obtain ⟨w⟩:=h.positive.pos_roots h.B
  obtain ⟨hz,hv⟩:=h.upper he
  have hp:=ht.trans_eq hv.symm
  rw [theta,beta,back_data h.B w]
  exact ⟨strong h.positive w h.B hz h.height hp ha,h.inside he (fun _ he hy=>no_second h.positive w h.B hz h.height hp ha he hy)⟩
theorem weak (he:vel f 0=0) (ht:tr f 0=0):0<room f ∧ 0<theta f:=by
  obtain ⟨w⟩:=h.positive.pos_roots h.B
  have hp:=h.positive.indefinite w
  have hh:=Tests.data (w.params.saddleRange_of_cases (.inl hp)) (w.change.equilibrium (h.upper he).1)
    (Tests.Roots.mot w h.height)
  have hy:=Tests.Roots.mot w (m:=Chart.offset f) h.height
  have hz:w.params.field.trace (w.change.map (Chart.offset f))=0:=by
    rw [Tests.Roots.scalar,(h.upper he).2,ht,mul_zero]
  rw [hh.2,FourCycles.Params.h] at hz
  have ha:(w.change.map (Chart.offset f)).2=w.params.A:=sub_eq_zero.mp
    ((mul_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right hy.ne')).resolve_right (by linarith only [hy]))
  have hu:w.params.α=0:=by simp [FourCycles.Params.α,←ha,hh.1]
  have hc:=FourCycles.Saddle.theta_pos _ hp
  rw [room,theta,back_data h.B w,slack,hu,zero_add]
  exact ⟨mul_pos hp.1 hc,hc⟩
theorem uniform_margin (hb:0<beta f) (hr:0<room f):Uniform f:=by
  obtain ⟨B,H,hH,hk⟩:=Bridge.align (show Pushes Id2 0 f f by simpa only [change_id] using change_spec Id2 0 f id_pos.ne') id_pos h.level h.toFace.sector.infty.1
  filter_upwards [hk,hH.eventually h.nearby,hH.eventually (h.continuity.1.eventually_const_lt hb),
    hH.eventually (h.continuity.2.2.eventually_const_lt hr)] with k hk hh hb hr he
  have hh:=hh hk.2.2
  obtain ⟨w⟩:=hh.positive.pos_roots hh.B
  rw [beta,back_data hh.B w] at hb
  rw [room,back_data hh.B w] at hr
  have ha:=hk.2.1.forward 0
  simp only [act_zero,zero_add,he] at ha
  apply Only.pull hk.2.1
  simp only [act_zero,zero_add]
  exact hh.inside ha fun _ hz hy=>lower_excluded hh.positive w hz hy hb hr
end Top
end Laguna
end Chambers.Sct.Inlet
