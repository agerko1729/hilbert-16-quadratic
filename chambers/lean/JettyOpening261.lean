import JettyGuard261
import JettyFlow261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Jetty
open FourCycles (Params launch markRay rayReturn)
open FourCycles.Confinement (HasRay)
open Wheel Lag Lift
variable {f g:Coeff} {m:Plane} {S K:Set Plane} {D J d:ℝ} {z:ℝ→Space}
open Ascend.Basin (Area Patch code form)
open Ascend.Basin.Turn (central)
variable {p:Params} {r:ℝ}
open Ascend.Basin (Index δ)
open Ascend.Basin.Vale (Core Above Pin)
open FourCycles.One.Stable (Cross)
open Bautin (model)
variable {a:Patch→Plane}
def crest (p:Params) (m:Plane) (d:ℝ):=fielded p m d (factor p m d)
theorem opening (h:Area p) (hm:m∈p.field.good) (hy:0<m.2) (hs:SimpleZeros (model p)) (ht:p.field.trace m<0)
    (hJ:Core p m J) (hg:Guard (central p m) K) (hk:Separate (central p m) K) (ha:Pin p m a):
    ∀ᶠ d in 𝓝[>] (0:ℝ),∃ x>J,Cross (crest p m d) (a (code (crest p m d))) x:=by
  obtain ⟨L,hL,hv⟩:=reach h hm hy hs ht hJ hg hk
  have hr:=hJ.2.1 J ⟨hJ.1,le_rfl⟩
  have ho:=limit hm.1 h.pos
  have hq:=ho.fst_nhds
  have hu:=ho.eventually ha.only
  have hmeas:=approx (m:=m) h.pos
  have hbig:∀ᶠ d in 𝓝 0,J<factor p m d*L:=
    (hmeas.1.mul_const L).eventually (Ioi_mem_nhds (by simpa using hL))
  have hneg:δ (form (code p)) (a (code p)) J<0:=by simpa [ha.point] using hJ.2.2
  have ht':=hq.eventually ((Ascend.Basin.Vale.echo_cont h.toIndex ha hm.1 hr).eventually_lt_const hneg)
  have hret:=(tendsto_const_nhds.prodMk_nhds hq).eventually (Ascend.Basin.Vale.echoes h.toIndex ha hm.1 hr).2
  have hh:=hu.and (hmeas.2.and (hbig.and (ht'.and hret)))
  filter_upwards [hv,hh.filter_mono nhdsWithin_le_nhds] with d hv hh
  let r:=factor p m d
  let b:=pole m d r
  let q:=crest p m d
  have he:q.field.eval b=0:=pole_zero hm.1 h.bank.ne' d r
  have ht:a (code q)=b:=hh.1 he
  have hm':Measure p m d r:=hh.2.1
  have hj:J≤r*L:=hh.2.2.1.le
  have hr:HasRay q.field b J:=ht ▸ hh.2.2.2.2
  have hn:δ q b J<0:=ht ▸ hh.2.2.2.1
  have hs:Scales r (bias (central p m) d) (central q b):=hm'.vel
  have hz:0<b.2:=mul_pos hm'.pos hy
  obtain ⟨D,hD,hb,hd⟩:=Lag.above he (Lag.updraft he hz) hr (sub_neg.mp hn) (Lag.shift he (hs.prior hm'.pos hv hj))
  have hc:ContinuousOn (δ q b) (Icc J D):=fun t hu=>
    (((hb t hu).regular he).1.sub analyticAt_id).continuousAt.continuousWithinAt
  obtain ⟨x,hx,hxe⟩:=intermediate_value_Icc hD.le hc ⟨hn.le,sub_nonneg.mpr hd.le⟩
  have hx':J<x:=hx.1.lt_of_ne (fun h=>hn.ne (h.symm ▸ hxe))
  exact ⟨x,hx',ht.symm ▸ (show Cross q b x from ⟨he,hz,hb x hx,sub_eq_zero.mp hxe⟩)⟩
end Chambers.Jetty