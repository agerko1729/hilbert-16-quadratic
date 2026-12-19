import SkiesLarchOpening261
import AscendBasinEnclose261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Larch
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)

open Chambers.Affine
open FourCycles.Confinement (sink_sign)
variable {m:Plane} {L R a b c d:ℝ}
theorem cut (hz:vel f m=0) (hh:Bare f m d) (hL:0<L) (hLR:L<R) (hR:R≤d)
    (hs:δ (field f) m L*δ (field f) m R<0):∃x∈Ioo L R,x∈hits (field f) m:=by
  have hi (r:ℝ) (hr:r∈Icc L R):=hh.2.1 _ ⟨hL.trans_le hr.1,hr.2.trans hR⟩
  have hc:ContinuousOn (δ (field f) m) (Icc L R):=fun u hu=>
    (((hi u hu).regular ((field_eval ..).trans hz)).1.sub analyticAt_id).continuousAt.continuousWithinAt
  have hv:0∈δ (field f) m '' Icc L R:=by
    rcases mul_neg_iff.mp hs with ha|ha
    · exact intermediate_value_Icc' hLR.le hc ⟨ha.2.le,ha.1.le⟩
    exact intermediate_value_Icc hLR.le hc ⟨ha.1.le,ha.2.le⟩
  obtain ⟨u,hu,he⟩:=hv
  exact ⟨u,⟨hu.1.lt_of_ne (fun e=>left_ne_zero_of_mul hs.ne (e ▸ he)),
    hu.2.lt_of_ne (fun e=>right_ne_zero_of_mul hs.ne (e ▸ he))⟩,hi u hu,he⟩
structure Gorge (f:Coeff) (m:Plane) (a b c d:ℝ):Prop where
  core:Bare f m d
  pos:0<a
  ab:a<b
  bc:b<c
  cd:c<d
  high:0<δ (field f) m a
  low:δ (field f) m b<0
  next:0<δ (field f) m c
theorem Gorge.absurd (h:Gorge f m a b c d) (hg:m∈(field f).good)
    (hh:(field f).T (1,0)=0) (ht:(field f).trace m<0):False:=by
  have hz:vel f m=0:=(field_eval _ _).symm.trans hg.1
  have ha:=h.ab.trans (h.bc.trans h.cd)
  have hb:=h.bc.trans h.cd
  obtain ⟨x,hx,hs⟩:=((show ∀ᶠx in 𝓝[>] (0:ℝ),x∈Ioo 0 a from Ioo_mem_nhdsGT h.pos).and
    ((sink_sign ⟨hg,ht⟩).filter_mono nhdsWithin_le_nhds)).exists
  have hl:=hs (h.core.2.1 x ⟨hx.1,(hx.2.trans ha).le⟩)
  obtain ⟨u,hu,h₁⟩:=cut hz h.core hx.1 hx.2 ha.le (mul_neg_of_neg_of_pos hl h.high)
  obtain ⟨v,hv,h₂⟩:=cut hz h.core h.pos h.ab hb.le (mul_neg_of_pos_of_neg h.high h.low)
  obtain ⟨w,hw,h₃⟩:=cut hz h.core (h.pos.trans h.ab) h.bc h.cd.le (mul_neg_of_neg_of_pos h.low h.next)
  obtain ⟨r,hr,h₄⟩:=cut hz h.core ((h.pos.trans h.ab).trans h.bc) h.cd le_rfl (mul_neg_of_pos_of_neg h.next h.core.2.2)
  exact Turn.no_four_hits hg hh ht.ne h₁ h₂ h₃ h₄ (hu.2.trans hv.1) (hv.2.trans hw.1) (hw.2.trans hr.1)
theorem Gorge.stays (h:Gorge f m a b c d) (hz:vel f m=0) (ht:tr f m=0) (hd:0<det f m):
    ∀ᶠ v in 𝓝 (f,m),vel v.1 v.2=0→Gorge v.1 v.2 a b c d:=by
  have hc(u:ℝ)(hu:u∈Ioc 0 d):ContinuousAt (fun v:Coeff×Plane=>δ (field v.1) v.2 u) (f,m):=
    (Vale.passes ((field_eval ..).trans hz) (h.core.2.1 _ hu)).1.continuousAt.comp_of_eq (show ContinuousAt (fun v:Coeff×Plane=>(v,u)) (f,m) by fun_prop) rfl
  filter_upwards [h.core.stays hz ht hd,
    (hc _ ⟨h.pos,(h.ab.trans (h.bc.trans h.cd)).le⟩).eventually_const_lt h.high,
    (hc _ ⟨h.pos.trans h.ab,(h.bc.trans h.cd).le⟩).eventually_lt_const h.low,
    (hc _ ⟨(h.pos.trans h.ab).trans h.bc,h.cd.le⟩).eventually_const_lt h.next]
    with v hv ha hb hc he using ⟨hv he,h.pos,h.ab,h.bc,h.cd,ha,hb,hc⟩
open Chart
theorem Gorge.weak (h:Gorge f m a b c d) (hz:vel f m=0) (ht:tr f m=0)
    (hd:0<det f m) (hr:Rect f) (hp:0<m.2):False:=by
  have hu:Tendsto (fun t=>(Tilt.move f t,m)) (𝓝[<] (0:ℝ)) (𝓝 (f,m)):=by
    simpa only [Tilt.stationary] using (((Tilt.cont f).tendsto 0).prodMk_nhds (tendsto_const_nhds (x:=m))).mono_left nhdsWithin_le_nhds
  have he:∀ᶠz:Coeff×Plane in 𝓝 (f,m),tr z.1 z.2^2<4*det z.1 z.2:=
    (Zeros.tr_continuous.pow 2).continuousAt.eventually_lt (continuous_const.mul Zeros.det_continuous).continuousAt
      (by change tr f m^2<4*det f m;rw [ht];linarith)
  obtain ⟨t,⟨hg,he⟩,hs⟩:=((hu.eventually ((h.stays hz ht hd).and he)).and self_mem_nhdsWithin).exists
  have hk:m∈zeros (Tilt.move f t):=by rw [Tilt.fixed];exact hz
  apply (hg hk).absurd ⟨(field_eval ..).trans hk,by rw [field_trace,field_det];exact he⟩
  · rw [field_T,Tilt.spec hr];simp [ang,hom]
  rw [field_trace,Tilt.rate hr,ht,zero_add];exact mul_neg_of_neg_of_pos hs hp
end Chambers.Skies.Median.Haven.Larch