import RawRight261
import FoldDescent261
import AscendIsolated261

/-! A signed shear in a rectangular chart. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct
open FourCycles (Plane launch markRay rayReturn)
open FourCycles.DoubleParams (SelfHit)
open FourCycles.Perko.Chart
abbrev RChart := FourCycles.Perko.Chart
variable {p : RChart} {m : Plane} {x s : ℝ}

def gap (p : RChart) (m : Plane) (s : ℝ) (z : ℝ×ℝ) := s * p.tippedGap m (s*z.1,z.2)
theorem gap_start : (fun r => gap p m s (0,r))=(fun r => s*(rayReturn p.field m r-r)) := by
  ext;simp [gap,tippedGap]

def curvature (p : RChart) (m : Plane) (s : ℝ) :=
  ∀ r, 0<r → SelfHit p.field m r → deriv (rayReturn p.field m) r=1 →
    s*iteratedDeriv 2 (rayReturn p.field m) r<0

structure Hit (p : RChart) (m : Plane) (x : ℝ) : Prop where
  zero : p.field.eval m=0
  upper : 0<m.2
  pos : 0<x
  hit : SelfHit p.field m x

namespace Hit
variable (h : Hit p m x)
include h

theorem tipped : SelfHit (p.tipped 0).field m x := by rw [tipped_zero];exact h.hit

theorem at_zero (s : ℝ) : gap p m s (0,x)=0 := by
  rw [congrFun gap_start x,FourCycles.rayReturn_eq h.pos h.hit,sub_self,mul_zero]

theorem regular (s : ℝ) : AnalyticAt ℝ (gap p m s) (0,x) ∧
    ∀ᶠ z in 𝓝 ((0:ℝ),x), FourCycles.Confinement.HasRay (p.tipped (s*z.1)).field m z.2 := by
  obtain ⟨ha,hb⟩ := tipped_regular_ray h.zero (tipped_ray_of_hit h.zero h.upper h.pos h.tipped)
  let f := fun z : ℝ×ℝ => (s*z.1,z.2)
  have hf : AnalyticAt ℝ f (0,x) := (analyticAt_const.mul analyticAt_fst).prod analyticAt_snd
  have he : f (0,x)=(0,x) := by simp [f]
  rw [←he] at ha hb
  exact ⟨analyticAt_const.mul (ha.comp hf),hf.continuousAt.eventually hb⟩

theorem increases (hs : s≠0) : 0<deriv (fun t => gap p m s (t,x)) 0 := by
  let D := fun t => p.tippedGap m (t,x)
  have hi : 0<deriv D 0 := tipped_increases h.zero h.upper h.pos h.tipped
  have hd : DifferentiableAt ℝ D 0 := differentiableAt_of_deriv_ne_zero hi.ne'
  have hc : HasDerivAt (fun t => s*t) s 0 := by simpa using (hasDerivAt_id' (0:ℝ)).const_mul s
  have ht : HasDerivAt (fun t => gap p m s (t,x)) (s*(deriv D 0*s)) 0 :=
    ((show HasDerivAt D (deriv D 0) (s*0) by simpa using hd.hasDerivAt).comp 0 hc).const_mul s
  rw [ht.deriv,show s*(deriv D 0*s)=s^2*deriv D 0 by ring]
  exact mul_pos (sq_pos_of_ne_zero hs) hi

theorem slope (hs : s≠0) :
    (deriv (fun r => gap p m s (0,r)) x=0 ↔ deriv (rayReturn p.field m) x=1) ∧
    deriv (deriv (fun r => gap p m s (0,r))) x=s*iteratedDeriv 2 (rayReturn p.field m) x := by
  have hw := tipped_ray_of_hit h.zero h.upper h.pos h.tipped
  rw [tipped_zero] at hw
  have ha := (hw.regular h.zero).1
  let D := rayReturn p.field m-id
  have hd : AnalyticAt ℝ D x := ha.sub analyticAt_id
  obtain ⟨h₁,h₂⟩ := FourCycles.DoubleParams.Moving.gap_derivs ha
  rw [gap_start]
  change (deriv (fun r => s*D r) x=0 ↔ _) ∧ deriv (deriv (fun r => s*D r)) x=_
  have he : deriv (fun r => s*D r)=ᶠ[𝓝 x] fun r => s*deriv D r :=
    hd.eventually_analyticAt.mono fun _ hr => (hr.differentiableAt.hasDerivAt.const_mul s).deriv
  change deriv D x = _ at h₁
  change deriv (deriv D) x = _ at h₂
  constructor
  · rw [he.self_of_nhds];change s*deriv D x=0 ↔ _;rw [h₁,mul_eq_zero,or_iff_right hs,sub_eq_zero]
  rw [he.deriv_eq,(hd.deriv.differentiableAt.hasDerivAt.const_mul s).deriv,h₂]

theorem fold (hs : s≠0) (hc : curvature p m s) (hd : deriv (fun r => gap p m s (0,r)) x=0) :
    deriv (deriv (fun r => gap p m s (0,r))) x<0 := by
  rw [(h.slope hs).2]
  exact hc x h.pos h.hit ((h.slope hs).1.mp hd)

end Hit
end Chambers.Sct
