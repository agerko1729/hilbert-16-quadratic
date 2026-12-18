import CoveDrop261

/-! A path on the simultaneous sheet thickens to a
    family of moves on the split side. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Cove
open FourCycles
variable {v:Site} {m:Plane} {p:Params} {z:ℝ}
open Fade (tower axis is_tower Domain)
variable {f:Coeff} {b:Plane} {P:ℝ→Plane} {x y:ℝ}

structure Current (b:Plane) (P:ℝ→Plane):Prop where
  chart:Chart b
  home:P 0=b
  smooth:AnalyticAt ℝ P 0
  leave:¬circuit (F (map b)) ∨ ∃ c:Knot (map b),∃ p:Board (map b) c,deriv (p.gap ∘ map ∘ P) 0<0
def splash (P:ℝ→Plane) (x t:ℝ):=drop (P t) (x*t)
def send (P:ℝ→Plane) (z:Plane):=tower (splash P z.1 z.2)
namespace Current
variable (g:Current b P)
include g
theorem start (x:ℝ):splash P x 0=axis (map b):=by simp [splash,g.home]
theorem begin (x:ℝ):send P (x,0)=map b:=by rw [send,g.start,is_tower g.chart.proper.1]
theorem range':∀ᶠ t in 𝓝 (0:ℝ),Chart (P t):=by
  have ht:Tendsto P (𝓝 0) (𝓝 b):=by rw [←g.home];exact g.smooth.continuousAt.tendsto
  exact ht.eventually g.chart.near
theorem back:(fun t=>send P (0,t)) =ᶠ[𝓝 0] map ∘ P:=by
  filter_upwards [g.range'] with t ht
  simpa only [send,splash,zero_mul,comp_apply] using ht.restore
theorem reg (x:ℝ):AnalyticAt ℝ (uncurry (splash P)) (x,0):=by
  have hh:AnalyticAt ℝ (fun w:Plane=>(P w.2,w.1*w.2)) (x,0):=
    (g.smooth.comp (f:=Prod.snd) (x:=(x,0)) analyticAt_snd).prod (analyticAt_fst.mul analyticAt_snd)
  have ht:AnalyticAt ℝ (uncurry drop) (P 0,x*0):=by rw [g.home];exact g.chart.drop
  exact ht.comp (f:=fun w:Plane=>(P w.2,w.1*w.2)) (x:=(x,0)) hh
theorem reg' (x:ℝ):AnalyticAt ℝ (send P) (x,0):=by
  have ht:AnalyticAt ℝ tower (splash P x 0):=by rw [g.start];exact g.chart.proper.domain.smooth
  exact ht.comp (f:=uncurry (splash P)) (x:=(x,0)) (g.reg x)
theorem fall (hx:0<x) (hy:y<0) (he:(decode (map b)).R y=0):
    deriv (fun t=>(decode (tower (splash P x t))).R y) 0<0:=by
  have hi:(plan (P 0)).R y=0:=by rw [g.home];exact he
  have ht:IsLocalMin (fun t=>(plan (P t)).R y) 0:=by
    filter_upwards [g.range'] with t h
    change (plan (P 0)).R y≤_
    rw [hi];exact h.old.opposite _ hy
  have h₁:DifferentiableAt ℝ (fun t=>(plan (P t)).R y) 0:=by
    have hh:=g.chart.R_smooth hy
    rw [←g.home] at hh
    exact hh.comp 0 g.smooth.differentiableAt
  have h₂:DifferentiableAt ℝ (fun t=>normal (P t) y) 0:=by
    have hh:=g.chart.weight_smooth y
    rw [←g.home] at hh
    exact hh.comp 0 g.smooth.differentiableAt
  have hd:=h₁.hasDerivAt.fun_sub (((hasDerivAt_id' (0:ℝ)).const_mul x).fun_mul h₂.hasDerivAt)
  have hh:(fun t=>(decode (tower (splash P x t))).R y) =ᶠ[𝓝 0] (fun t=>(plan (P t)).R y-x*t*normal (P t) y):=
    g.range'.mono fun t h=>balanceC h (x*t) y
  rw [(hd.congr_of_eventuallyEq hh).deriv,ht.deriv_eq_zero,g.home]
  simpa only [mul_one,mul_zero,zero_mul,add_zero,zero_sub,neg_lt_zero] using mul_pos hx (g.chart.normal hy)
end Current

end Chambers.Sct.Jump.Shoal.Cove
