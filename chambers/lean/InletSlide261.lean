import InletRide261

/-! Strict derivative of the closed ray along horizontal
    shear, at fixed launch. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Hit
variable {a:Sheet}
def sh:Coeff:=![0,-1,1,0,-1,0,0,0,0,0,0,0]
theorem sheared (a:Sheet) (t:ℝ):a.F t=a.F 0-t • sh:=by funext i;fin_cases i <;>simp [Sheet.F,sh];ring
theorem dsh (a:Sheet) (t:ℝ):HasDerivAt a.F (-sh) t:=by
  rw [show a.F=fun t=>a.F 0-t • sh from funext (sheared a)]
  simpa using ((hasDerivAt_id' t).smul_const sh).const_sub (a.F 0)
theorem shv (f:Coeff) (he:(vel f p).2=Q p):wedge (vel sh p) (vel f p)= -(Q p)^2:=by
  unfold wedge;rw [he];simp [sh,Q,Y,vel,hom];ring
theorem Root.shear (h:Root (a.F t) x):fderiv ℝ D (a.F t,x) (sh,0)<0:=by
  have he:((field (a.F t)).eval (peg x)).2=x:=by rw [field_eval,a.transverse];simp [peg]
  refine descent h.1 (a.mark _).1 h.2 (h.radius.trans_eq he.symm) ?_
  intro T z hz
  have hc:Continuous (fun p=> (Q p)^2):=by unfold Q Y;fun_prop
  refine ⟨fun _=>0,fun s=>(Q (z s))^2,by simp,rfl,?_,?_,fun _ _=>sq_nonneg _,0,⟨le_rfl,hz.pos.le⟩,?_⟩
  · intro s hs
    change HasDerivAt (fun _=>0) (tr (a.F t) (z s)*0+wedge (vel sh (z s)) (vel (a.F t) (z s))+(Q (z s))^2) s
    rw [shv _ (a.transverse t _),mul_zero,zero_add,neg_add_cancel]
    exact hasDerivAt_const _ _
  · intro s hs;exact (hc.continuousAt.comp (hz.ode s hs).continuousAt).continuousWithinAt
  change 0<(Q (z 0))^2
  rw [hz.start,upQ];exact sq_pos_of_pos h.radius
theorem Root.tipped (h:Root (a.F t) x):0<deriv (fun s=>D (a.F s,x)) t:=by
  have hh:HasDerivAt (D ∘ fun s=>(a.F s,x)) (fderiv ℝ D (a.F t,x) (-sh,0)) t:=
    (regular h.1 (a.mark _).1).1.differentiableAt.hasFDerivAt.comp_hasDerivAt t ((dsh a t).prodMk (hasDerivAt_const t x))
  change 0<deriv (D ∘ fun s=>(a.F s,x)) t
  rw [hh.deriv,show (-sh,(0:ℝ))= -(sh,0) by simp,map_neg]
  exact neg_pos.mpr h.shear
theorem Root.cross (h:Root (a.F t) x) (v:a.Valid) (ht:t∈v.route.interval):∃G,v.route.Crossing t x G:=by
  obtain ⟨G,hG,he⟩:=h.orbit (a.mark _).1
  have hs:=v.route.guard ht hG (a.peg_polar (v.narrow ht).le hG he).1
  exact ⟨G,ht,h.radius,hG,hs.orbit_rim hG he⟩
theorem Root.isolated (h:Root (a.F t) x) (v:a.Valid) (ht:t∈v.route.interval):
    ∀ᶠ y in 𝓝[≠] x,D (a.F t,y)≠0:=by
  let d:=fun u:ℝ=>D (a.F t,u)
  have hi:x∈Ioc 0 x:=⟨h.radius,le_rfl⟩
  have ha:AnalyticOnNhd ℝ d (Ioc 0 x):=fun y hy=>(regular (h.shelf (v.narrow ht).le y hy) (a.mark _).1).1.comp
    (analyticAt_const.prod analyticAt_id)
  rcases (ha x hi).eventually_eq_zero_or_eventually_ne_zero with he|he
  · have hh:=ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_Ioc hi he
    obtain ⟨y,hy,hD⟩:=h.inside (v.narrow ht).le (strong ht.1 (v.narrow ht))
    exact (hD.ne' (hh ⟨hy.1,hy.2.le⟩)).elim
  exact he
end Hit
end Chambers.Sct.Inlet
