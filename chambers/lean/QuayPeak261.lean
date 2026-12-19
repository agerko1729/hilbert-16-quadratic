import QuayLimit261
import KeelRemote261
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

structure Peak (v:Site) (a:Site→Plane):Prop where
  sound : Trident.Sound (decode v) (a v)
  pin : Pin (decode v) (a v) a
  trace : (decode v).field.trace (a v)≤0
  sun : 0≤Trident.G (decode v)

namespace Peak
variable (k:Peak v a)
include k
theorem index:Index (decode v):=k.sound.toArea.toIndex
theorem room:Corners.Room (F v) (a v):=Quay.room k.sound
theorem eval:(decode v).field.eval (a v)=0:=k.sound.mark
theorem height:0<(a v).2:=k.sound.up
theorem pos:0<(decode v).field.det (a v):=k.sound.det
theorem smooth:AnalyticAt ℝ a v:=k.pin.smooth
theorem solve:∀ᶠ w in 𝓝 v,vel (F w) (a w)=0:=
  k.pin.trueAt.mono (fun _ h=>(Ascend.evalu _ _).symm.trans h)
theorem works:ContinuousAt F v:=model_cont k.index
theorem trace_eq:(decode v).field.trace (a v)=0 ↔ (decode v).α=0:=by
  refine ⟨fun h=>(k.sound.toArea.at_vertex k.eval k.height h).2.pole,?_⟩
  intro h
  have hw:Mark (decode v):=⟨k.sound.toArea,h⟩
  have he:a v=Ascend.vertex (decode v):=
    k.sound.toArea.same k.eval hw.zero k.height k.sound.toArea.pos k.pos.le hw.positive.le
  rw [he,hw.weak]
theorem tr_neg (h:0<(decode v).α):(decode v).field.trace (a v)<0:=
  k.trace.lt_of_ne fun e=>h.ne' (k.trace_eq.mp e)
theorem at_ray (h:returns a v x):AnalyticAt ℝ (D a) (x,v) ∧ ∀ᶠ w:Node in 𝓝 (x,v),returns a w.2 w.1:=
  Vale.echoes k.index k.pin k.eval h
theorem at_hit (h:Hit a v x):AnalyticAt ℝ (D a) (x,v):=(k.at_ray h.ray).1
theorem at_slope (h:Hit a v x):AnalyticAt ℝ (dr a) (x,v):=
  ((k.at_hit h).fderiv.contDiffAt.clm_apply contDiffAt_const).analyticAt
theorem good (h:Hit a v x):a v∈(decode v).field.good:=enclosed_good h.surrounds k.eval
theorem window (h:Sct.Jump.window a v l r):∀ᶠ w in 𝓝 v,Sct.Jump.window a w l r:=
  Jetty.band k.index k.pin k.eval h
theorem ca (h:returns a v y):ContinuousAt (fun w=>D a (y,w)) v:=Vale.echo_cont k.index k.pin k.eval h
theorem alt:0<Trident.G (decode v) ∨ ¬circuit (F v):=
  k.sun.lt_or_eq.imp_right (fun e=>k.sound.edgeCase e.symm k.trace)
theorem sunny (hc:circuit (F v)):0<Trident.G (decode v):=k.alt.resolve_right (not_not.mpr hc)
theorem focus (hz:(decode v).α=0):a v=Focus.mark (decode v) ∧ Focus.Weak (decode v):=by
  obtain ⟨he,hw⟩:=k.sound.toArea.at_vertex k.eval k.height (k.trace_eq.mpr hz)
  exact ⟨he,k.index.low,k.index.right,hw.toArea.pos,hz,hw.toArea.theta.trans hw.toArea.back,hw.positive⟩
theorem tiny (hz:(decode v).α=0):
    ∃r>0,∀ᶠ w in 𝓝 v,Shelf a w r:=by
  obtain ⟨he,hm⟩:=k.sound.toArea.at_vertex k.eval k.height (k.trace_eq.mpr hz)
  have ht:ZeroTrace (field (F v)) (a v):=he.symm ▸ Vale.point_trace hm
  obtain ⟨H⟩:=ht.sectionFlow
  obtain ⟨R,hR,hg⟩:=prod_radius (FourCycles.Confinement.Hopf.hasRay H ht)
  have hv:ContinuousAt (fun w=>(F w,a w)) v:=k.works.prodMk k.smooth.continuousAt
  refine ⟨R/2,half_pos hR,?_⟩
  filter_upwards [((Chambers.Hopf.params.tendsto _).comp hv.tendsto).eventually hg,k.pin.trueAt] with w hh hs x hx
  simp only [Function.comp_apply,F,model_field,Flow.field_coefficients] at hh
  exact hh x ((abs_of_pos hx.1).trans_lt (hx.2.trans_lt (half_lt_self hR))) hs hx.1
end Peak
end Chambers.Quay
