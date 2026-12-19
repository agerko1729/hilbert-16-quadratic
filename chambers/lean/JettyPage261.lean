import JettyDock261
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
  (H:Signed (field (model p)) (Ascend.vertex p))
@[simp] theorem depth_paint (z:Space) (e d:ℝ):Vale.depth (paint z e d)=d:=by
  simp [Vale.depth,paint,cap,ChamberWeakPath.jh,Ascend.height,Ascend.base,Ascend.ceiling,canvas,Basin.form,Params.t]
  ring
theorem back (v:Site):paint (axis v) v.2.2.1 (Vale.depth v)=v:=by
  ext <;>simp [Vale.depth,Sct.Jump.Fade.axis,paint,cap,ChamberWeakPath.jh,Ascend.height,Ascend.base,Ascend.ceiling,canvas,Basin.form,Params.t]
  ring
def page (p:Params) (t:ℝ):=paint (axis (code p)) (p.e+t) 0
include h
theorem page_zero:page p 0=code p:=by
  unfold page;rw [add_zero,←Vale.depth_zero h.mark];exact back _
theorem grade_add (t:ℝ):Shelf.grade (decode (page p t))=(p.k-p.q*p.A)*t:=by
  have he: Shelf.grade (decode (page p t))=Shelf.grade p+(p.k-p.q*p.A)*t:=by
    unfold Shelf.grade Shelf.power Shelf.red
    change (p.q*p.A-p.k)*((p.C+(1+p.q)*p.t^2)*(1-p.A)-(p.e+t))+p.k*(1+p.A)^2*p.θ=_
    ring
  rw [he,(Vale.grade_eq_zero h.mark).mpr h.first,zero_add]
include ha
theorem tuned_zero:tuned a H (0,code p)=0:=by
  have he:Vale.Germ.cap (code p) 0=code p:=by rw [←Vale.depth_zero h.mark,Vale.Germ.cap_back]
  change Vale.Germ.W (Vale.Germ.gap a H) (code p,0)/Vale.Germ.scale a H (0,code p)=0
  rw [(Vale.Germ.jets h.mark ha H h.strength h.first).self_of_nhds.2,he,form_code,
      (Vale.grade_eq_zero h.mark).mpr h.first,zero_mul,zero_div]
theorem tuned_gain:0<deriv (fun t=>tuned a H (0,page p t)) 0:=by
  have hr:0<deriv (fun t=>Shelf.grade (decode (page p t))) 0:=by
    simp_rw [h.grade_add]
    rw [(hasDerivAt_const_mul _).deriv]
    exact ChamberWeakPath.pos h.toWall
  have hs:DifferentiableAt ℝ (page p) 0:=by
    unfold page paint cap ChamberWeakPath.jh;fun_prop
  exact Vale.Germ.tuned_rises h.mark ha H h.strength h.first hs h.page_zero
    (Eventually.of_forall fun _=>depth_paint ..) hr
end Dock
end Chambers.Jetty