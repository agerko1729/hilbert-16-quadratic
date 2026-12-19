import QuayShape261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Quay
open FourCycles Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
open Ascend.Basin.Vale (Pin echo)
variable {p:Params} {m:Plane} {x y s t l r L I J:ℝ} {a:Patch→Plane} {u v d:Patch} {f:Coeff}
open Sct.Jump (Site Node F decode D dr dr_eq Hit returns window)
open Sct.Jump.Shoal.Keel (Shelf Visits)
open Sct.Jump (B Knot)
open Sct.Jump.Wire.Flex (Panel)
variable {c:Knot v} {z:ℝ}
open Sct.Jump.Reed (lane begin analytic derivative)
open Sct.Jump (scalar)
open Sct.Jump.Reed (edge alpha value)
open FourCycles.Restoration Ascend.Motion
open ChamberSourceVariation (ray)
open Sct.Jump (g g₀ g_smooth view_eq ratio_eq cols)
open Sct.Jump (Guide Rising tune tune_zero)
open Sct.Jump.Shoal.Keel (line line_move linear speed rising descend)
open Rock.Beacon (pack input forceGap)
open ChamberResponse (yA)
open Sct.Jump.Wire (vector)
open Sct.Jump.Fade (score)
variable {q C A Z:ℝ}

def Harbor (f:Coeff) (v:Site):=Settle f v ∧ (decode v).α=0 ∧ (∃a,Peak v a) ∧
  (Sct.Jump.Fade.score (decode v)=0 ∨ (0<Sct.Jump.Fade.score (decode v) ∧ ¬circuit (F v) ∧ ¬∃G,(field (F v)).PeriodicOrbit G))
structure Cargo (f:Coeff) (v:Site):Prop extends Initial v where
  settle:Settle f v
  inner:∃a x,Peak v a ∧ Inner a v x
structure Blocked (f:Coeff):Prop where
  one:(field f).cycles.encard=1
  stuck:∀v,¬Harbor f v
theorem Blocked.turn (hf:Blocked f) (h:Label f v):∃ w,w.1=v.1 ∧ w.2.1=v.2.1 ∧ Cargo f w:=by
  obtain ⟨x,_,hh⟩:=stop h.1 h.2
  let w:=lane v x
  obtain ⟨a,k⟩:=hh.toShore.peak
  rcases hh.fit.shift.eq_or_lt with hz|ha
  · have hb:=hh.fit.area.theta.trans hh.fit.area.back
    have hs:0<Sct.Jump.Fade.score (decode w):=sub_pos.mpr ((lt_div_iff₀ hb).mpr (by rw [mul_comm];exact hh.fit.limit))
    exact (hf.stuck w ⟨hh.arrive.settle,hz.symm,⟨a,k⟩,.inr ⟨hs,hh.arrive.clear hh.toShore hf.one,hh.none hf.one hz.symm k⟩⟩).elim
  obtain ⟨r,hr⟩:=hh.contact hf.one ha k
  exact ⟨w,rfl,rfl,⟨⟨hh.toShore,ha⟩,hh.arrive.settle,a,r,k,hr⟩⟩
theorem Cargo.owns (h:Cargo f v) (k:Peak v a):∃x,Inner a v x:=by
  obtain ⟨b,x,hb,hx⟩:=h.inner
  have he:b v=a v:=k.room.unique hb.room.zero hb.room.det.le
  have hu:=hb.convert.mp hx.1
  rw [he] at hu
  refine ⟨x,k.convert.mpr hu,?_⟩
  intro y hy hy'
  have ht:=hx.2 _ hy hy'
  change δ (decode v) (b v) y≤0 at ht
  rw [he] at ht;exact ht

theorem index (hl:-(1/2)<p.q) (hq:p.q<0) (ht:0<p.θ):Index p:=by
  have hu:0<p.k:=by unfold Params.k;linarith
  have hA:0<1+2*p.q:=by linarith
  have hk:=div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hq (show 0<1+p.q by linarith)) (mul_pos hu (sq_pos_of_pos hA))
  have hc:0<p.C:=by unfold Params.θ at ht;linarith only [ht,hk]
  exact ⟨hl,by linarith,hq.ne,hc.ne',ht⟩
theorem persistence {ι:Type*} {l:Ultrafilter ι} {b:ι→Site} (hi:Index (decode v)) (hq:v.1.1<0)
    (hv:Tendsto b l (𝓝 v)) (hh:∀ᶠ i in (l:Filter ι),Cargo f (b i)):∃a,Peak v a:=by
  let p:=decode v
  have h:Area p:=Area.closed (q:=fun i=>decode (b i)) hi hv (hh.mono fun _ h=>h.fit.area)
  have hc:ContinuousAt F v:=model_cont hi
  have hF:=hc.tendsto.comp hv
  obtain ⟨R,_,hR⟩:=Zeros.uniform_bound (f:=F v) (leading_of_good_infinity h.infinity)
  have he:∀ᶠ i in (l:Filter ι),∃m,m∈(field (F (b i))).good ∧ 0<m.2 ∧ tr (F (b i)) m≤0:=by
    filter_upwards [hh] with i hh
    obtain ⟨a,x,h,hx⟩:=hh.inner
    exact ⟨_,h.good hx.1.1,h.height,(Ascend.trace ..).symm.trans_le h.trace⟩
  obtain ⟨z,hz⟩:=he.choice
  have ht:∀ᶠ i in (l:Filter ι),z i∈Metric.closedBall 0 R:=by
    filter_upwards [hz,hF.eventually hR] with i hz hr
    exact hr ((field_eval ..).symm.trans hz.1.1)
  obtain ⟨m,_,hm⟩:=(isCompact_closedBall (0:Plane) R).ultrafilter_le_nhds' (l.map z) ht
  change Tendsto z l (𝓝 m) at hm
  have hj:=hF.prodMk_nhds hm
  have he:p.field.eval m=0:=by
    have he:Continuous (fun w:Coeff×Plane=>vel w.1 w.2):=by unfold vel hom;fun_prop
    rw [evalu]
    exact tendsto_nhds_unique (he.continuousAt.tendsto.comp hj)
      (tendsto_const_nhds.congr' (hz.mono fun _ h=>((field_eval ..).symm.trans h.1.1).symm))
  have hy:0<m.2:=(ge_of_tendsto hm.snd_nhds (hz.mono fun _ h=>h.2.1.le)).lt_of_ne (axis_zero h he).1.symm
  have htr:=Zeros.tr_continuous.continuousAt.tendsto.comp hj
  have hdet:=Zeros.det_continuous.continuousAt.tendsto.comp hj
  have hs:p.field.trace m≤0:=(Ascend.trace ..).trans_le (le_of_tendsto htr (hz.mono fun _ h=>h.2.2))
  have hd:0<p.field.det m:=by
    by_cases hh:p.field.trace m=0
    · obtain ⟨hm,hu⟩:=h.at_vertex he hy hh
      rw [hm];exact hu.positive
    have hb:(tr (model p) m)^2≤4*det (model p) m:=by
      apply le_of_tendsto_of_tendsto (htr.pow 2) (hdet.const_mul 4)
      filter_upwards [hz] with i hi
      simpa only [comp_apply,←field_trace,←field_det] using hi.1.2.le
    rw [←field_trace,←field_det,model_field] at hb
    linarith only [hb,sq_pos_of_ne_zero hh]
  obtain ⟨a,ha⟩:=existence hi hy he hd
  have hg:0≤Trident.G p:=ge_of_tendsto ((Trident.cont_data h hq m).1.tendsto.comp hv) (hh.mono fun _ h=>h.fit.sun.le)
  have hh:a v=m:=ha.point
  subst m;exact ⟨a,⟨h,hq,he,hd,hy⟩,ha,hs,hg⟩
end Chambers.Quay
