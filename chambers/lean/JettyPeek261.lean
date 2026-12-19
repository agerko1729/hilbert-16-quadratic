import JettyLabel261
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
def map (w:Key):Site:=lift p (w,s.e w)
def view (w:Key):Observation:=(rod w,s.map w,a (s.map w))
include h
theorem at_point:s.map (point p)=code p:=by rw [map,s.value];exact h.center
theorem reg_map:ContDiffAt ℝ 1 s.map (point p):=by
  have hu:ContDiffAt ℝ 1 (lift p) (point p,s.e (point p)):=by rw [s.value];exact h.lift_reg
  exact hu.comp (point p) (contDiffAt_id.prodMk s.reg)
theorem upto:Tendsto s.map (𝓝 (point p)) (𝓝 (code p)):=by
  rw [←s.at_point h];exact (s.reg_map h).continuousAt
include ha
theorem peek:Tendsto s.view (𝓝 (point p)) (𝓝 (initial p)):=by
  have hv:=s.upto h
  have hh:=ha.smooth.continuousAt.tendsto.comp hv
  rw [ha.point] at hh
  exact (show ContinuousAt rod (point p) by unfold rod;fun_prop).tendsto.prodMk_nhds (hv.prodMk_nhds hh)
theorem shooting:∀ᶠ w in 𝓝 (point p),w∈Quarter → Shoots (s.view w):=by
  have hv:Tendsto (fun w=>(rod w,s.map w)) (𝓝 (point p)) (𝓝 (0,code p)):=
    (show ContinuousAt rod (point p) by unfold rod;fun_prop).tendsto.prodMk_nhds (s.upto h)
  filter_upwards [s.test,(s.upto h).eventually ha.trueAt,
    hv.eventually (Vale.Germ.formula h.mark ha H h.strength h.first)] with w hh he hp hw
  have ht:Vale.depth (s.map w)=rod w^2*Sct.Jump.Fade.Patch.bias w:=depth_paint ..
  have hl:=sq_pos_of_pos hw.1
  refine ⟨he,ht.trans_lt (mul_neg_of_pos_of_neg hl hw.2.1),hw.1,?_⟩
  obtain ⟨hu,hv⟩:=hp hw.1
  change 0<δ (Basin.form (s.map w)) (a (s.map w)) (rod w)
  change tuned a H (rod w,s.map w)+Sct.Jump.Fade.Patch.bias w-Sct.Jump.Fade.Patch.gain w=0 at hh
  rw [hv,ht,←mul_add,add_comm (Sct.Jump.Fade.Patch.bias w),sub_eq_zero.mp hh]
  exact mul_pos (mul_pos hw.1 hu) (mul_pos hl hw.2.2)
end Solve
end Dock
end Chambers.Jetty