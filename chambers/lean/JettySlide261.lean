import JettyLocal261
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
open Sct.Jump.Fade.Patch (rise)
open Sct.Jump.Wire.Flex (Panel)
open ChamberWeakPath (curve)
variable (X:ℝ)

def slide (w:Key×ℝ):Key:=(rise X w.1.1 w.2,w.1.2)
@[simp] theorem start (w:Key):slide X (w,0)=w:=by simp [slide,Sct.Jump.Fade.Patch.rise]
theorem shift (t:ℝ):slide X (point p,t)=point (curve p X t):=rfl
theorem stays (w:Key) (t:ℝ) (hw:w∈Quarter):slide X (w,t)∈Quarter:=hw
theorem smooth:ContDiff ℝ 1 (slide X):=by unfold slide Sct.Jump.Fade.Patch.rise;fun_prop
theorem flows:Tendsto (slide X) (𝓝 (point p,0)) (𝓝 (point p)):=by
  simpa using (smooth X).continuous.tendsto (point p,0)
include h
theorem persists:∀ᶠ t in 𝓝 0,Dock (curve p X t):=by
  filter_upwards [ChamberWeakPath.retains h.toWall X] with t ht
  exact ⟨ht,h.dn⟩
theorem toward:Tendsto (fun t=>code (curve p X t)) (𝓝 0) (𝓝 (code p)):=by
  have hu:ContinuousAt (fun t=>code (curve p X t)) 0:=
    (Sct.Jump.Fade.Route.smooth (v:=code p) h.toWall X).continuousAt
  simpa [ChamberWeakPath.at_zero h.toWall X] using hu.tendsto
def Downhill (g:Site→ℝ):Prop:=deriv (fun t=>g (code (curve p X t))) 0<0
omit h
namespace Solve
variable (s:Solve a H)
def go:=s.map ∘ slide X
@[simp] theorem begin (w:Key):s.go X (w,0)=s.map w:=by simp [go]
include h ha
theorem travels:∀ᶠ t in 𝓝 0,s.view (slide X (point p,t))=initial (curve p X t):=by
  filter_upwards [(h.toward X).eventually (s.sheet h ha),h.persists X] with t ht hv
  rw [shift];exact ht hv
theorem descends {g:Site→ℝ} (hg:AnalyticAt ℝ g (code p)) (hd:Downhill (p:=p) X g):
    ∀ᶠ w in 𝓝 (point p,(0:ℝ)),0<w.2 → g (s.go X w)<g (s.map w.1):=by
  let G:=fun w=>g (s.go X w)
  have hu:ContDiffAt ℝ 1 s.map (slide X (point p,0)):=by rw [start];exact s.reg_map h
  have hv:ContDiffAt ℝ 1 g (s.go X (point p,0)):=by rw [begin,s.at_point h];exact hg.contDiffAt
  have hh:ContDiffAt ℝ 1 G (point p,0):=hv.comp _ (hu.comp _ (smooth X).contDiffAt)
  have he:(fun t=>G (point p,t))=ᶠ[𝓝 0](fun t=>g (code (curve p X t))):=by
    filter_upwards [s.travels h ha X] with t ht
    exact congrArg (fun w:Observation=>g w.2.1) ht
  have ht:0<deriv (fun t=>(-G) (point p,t)) 0:=by
    change 0<deriv (-(fun t=>G (point p,t))) 0
    have hh:=neg_pos.mpr (he.deriv_eq.trans_lt hd)
    simpa using hh
  filter_upwards [Sct.Jump.Fade.Patch.growth hh.neg ht] with w hw hs
  simpa only [Pi.neg_apply,neg_lt_neg_iff,G,begin] using hw hs
end Solve
end Dock
end Chambers.Jetty