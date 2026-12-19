import JettyRecover261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Jetty
open FourCycles Saddle Restoration Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
variable {p:Params} {m:Plane} {x y L I J:ℝ}
open Sct.Jump (Site F decode)
open Sct.Jump.Fade (axis paint ink tower)
open ChamberWeakWall (Wall)
variable {v:Site} {z:Space}
namespace Dock
open Vale (Pin)
open Vale.Germ (tuned)
open Sct.Jump.Fade (cap canvas)
variable (h:Dock p) {a:Site→Plane} (ha:Pin p (Ascend.vertex p) a)
  {H:Signed (field (model p)) (Ascend.vertex p)}
open Sct.Jump.Fade.Patch (Key floor rod bias gain Quarter Border)
variable {f:Coeff}
namespace Solve
variable (s:Solve a H)
theorem point_cont:Continuous (fun v:Site=>point (decode v)):=by
  unfold point Sct.Jump.Fade.Patch.floor Sct.Jump.Fade.axis code decode Ascend.base;fun_prop
include h ha
theorem sheet:∀ᶠ v in 𝓝 (code p),Dock (decode v) → s.view (point (decode v))=initial (decode v):=by
  let off (v:Site):=v.2.2.1-p.e
  have hz:off (code p)=0:=sub_self _
  have hv:Continuous off:=by unfold off;fun_prop
  have ho:Tendsto (fun v:Site=>(point (decode v),off v)) (𝓝 (code p)) (𝓝 (home p)):=by
    unfold home;rw [←hz];exact (point_cont.tendsto _).prodMk_nhds (hv.tendsto _)
  filter_upwards [ho.eventually s.unique,Vale.Germ.jets h.mark ha H h.strength h.first,
    Vale.bud_near h.mark ha] with v hu hj hh k
  have he:Vale.depth v=0:=Vale.depth_zero k.mark
  have ht:Vale.Germ.cap v 0=v:=by rw [←he,Vale.Germ.cap_back]
  have hv:tuned a H (0,v)=0:=by
    change Vale.Germ.W (Vale.Germ.gap a H) (v,0)/Vale.Germ.scale a H (0,v)=0
    have hz:Shelf.grade (Basin.form v)=0:=(Vale.grade_eq_zero k.mark).mpr k.first
    rw [hj.2,ht,hz,zero_mul,zero_div]
  let w:=point (decode v)
  have hm:lift p (w,off v)=v:=by
    change paint (axis v) (p.e+(v.2.2.1-p.e)) ((0:ℝ)^2*0)=v
    rw [mul_zero,add_sub_cancel,←he];exact back _
  have h₀:problem a H (w,off v)=0:=by
    change tuned a H (0,lift p (w,off v))+0-0=0
    rw [hm,hv,add_zero,sub_zero]
  have hg:s.e w=off v:=hu h₀
  have hw:s.map w=v:=by rw [map,hg,hm]
  change (0,s.map w,a (s.map w))=(0,v,Ascend.vertex (Basin.form v))
  rw [hw,(hh he).2]
end Solve
end Dock
end Chambers.Jetty