import JettyPage261
import StrandStep261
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
open Sct.Jump.Fade.Patch (Key floor rod bias gain Quarter Border)
def point (p:Params):=Sct.Jump.Fade.Patch.floor (axis (code p))
def home (p:Params):Key×ℝ:=(point p,0)
def lift (p:Params) (w:Key×ℝ):=paint w.1.1 (p.e+w.2) (rod w.1^2*Sct.Jump.Fade.Patch.bias w.1)
def problem (a:Site→Plane) (H:Signed (field (model p)) (Ascend.vertex p)) (w:Key×ℝ):=
  tuned a H (rod w.1,lift p w)+Sct.Jump.Fade.Patch.bias w.1-Sct.Jump.Fade.Patch.gain w.1
theorem lift_eq (t:ℝ):lift p (point p,t)=page p t:=by simp [lift,page,point,Sct.Jump.Fade.Patch.floor,rod]
theorem problem_eq (t:ℝ):problem a H (point p,t)=tuned a H (0,page p t):=by
  simp [problem,point,Sct.Jump.Fade.Patch.floor,rod,Sct.Jump.Fade.Patch.bias,Sct.Jump.Fade.Patch.gain,lift,page]
include h
theorem center:lift p (home p)=code p:=(lift_eq _).trans h.page_zero
theorem lift_reg:ContDiffAt ℝ 1 (lift p) (home p):=by
  have he:1+2*p.q≠0:=h.mark.bank.ne'
  unfold lift paint cap ChamberWeakPath.jh Params.t canvas rod Sct.Jump.Fade.Patch.bias home point Sct.Jump.Fade.Patch.floor Sct.Jump.Fade.axis
  dsimp only;fun_prop (disch:=assumption)
include ha
theorem problem_zero:problem a H (home p)=0:=by rw [home,problem_eq,h.page_zero,h.tuned_zero ha H]
theorem problem_reg:ContDiffAt ℝ 1 (problem a H) (home p):=by
  let w:=fun z:Key×ℝ=>(rod z.1,lift p z)
  have hw:ContDiffAt ℝ 1 w (home p):=(by unfold w rod;exact contDiffAt_fst.snd.fst.fst.prodMk h.lift_reg)
  have hh:w (home p)=(0,code p):=by unfold w;rw [h.center];rfl
  have ht:ContDiffAt ℝ 1 (tuned a H) (w (home p)):=by rw [hh];exact Vale.Germ.tuned_reg h.mark ha
  exact ((ht.comp _ hw).add (show ContDiffAt ℝ 1 (fun z:Key×ℝ=>Sct.Jump.Fade.Patch.bias z.1) _ by unfold Sct.Jump.Fade.Patch.bias;fun_prop)).sub
    (show ContDiffAt ℝ 1 (fun z:Key×ℝ=>Sct.Jump.Fade.Patch.gain z.1) _ by unfold Sct.Jump.Fade.Patch.gain;fun_prop)
omit h ha
structure Solve (a:Site→Plane) (H:Signed (field (model p)) (Ascend.vertex p)) where
  e:Key→ℝ
  value:e (point p)=0
  reg:ContDiffAt ℝ 1 e (point p)
  test:∀ᶠ z in 𝓝 (point p),problem a H (z,e z)=0
  unique:∀ᶠ w in 𝓝 (home p),problem a H w=0 → e w.1=w.2
include h ha
theorem solve:Nonempty (Solve a H):=by
  have hc:=h.problem_reg ha H
  have hp:0<deriv (fun t=>problem a H (point p,t)) 0:=by
    simp_rw [problem_eq];exact h.tuned_gain ha H
  have hd:HasDerivAt (fun t=>problem a H (point p,t)) (fderiv ℝ (problem a H) (home p) (0,1)) 0:=
    (hc.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt _
      ((hasDerivAt_const _ (point p)).prodMk (hasDerivAt_id' _))
  rw [hd.deriv] at hp
  have hi:(fderiv ℝ (problem a H) (home p) ∘L .inr ℝ Key ℝ).IsInvertible:=by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hp.ne'),?_⟩
    ext;simp
  have hn:(1 : WithTop ℕ∞)≠0:=by norm_num
  refine ⟨⟨hc.implicitFunction hn hi,hc.implicitFunction_apply_self hn hi,
    hc.contDiffAt_implicitFunction hn hi,?_,?_⟩⟩
  · filter_upwards [hc.eventually_apply_implicitFunction hn hi] with w hw
    exact hw.trans (h.problem_zero ha H)
  filter_upwards [hc.eventually_apply_eq_iff_implicitFunction hn hi] with w hw he
  exact hw.mp (he.trans (h.problem_zero ha H).symm)
end Dock
end Chambers.Jetty