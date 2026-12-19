import InletDrum261

/-! Velocity of the simultaneous three-variable deformation. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable (a:Sheet) (c t:ℝ)
theorem dsideW (hx:0<x) (hv:x<a.v):HasDerivAt a.sideW (a.turnW x).wheel x:=by
  have h:=sub_pos.mpr hv
  have hi:a.v/x-1≠0:=(sub_pos.mpr ((one_lt_div hx).mpr hv)).ne'
  refine (((hasDerivAt_const x ((a.w-a.v)*(a.v-1))).div ((hasDerivAt_id' x).const_sub a.v) h.ne').const_add a.v).congr_deriv ?_
  change _=(a.sideW x/x-a.v/x)/(a.v/x-1)
  unfold sideW;field_simp;ring
theorem dexcess (hx:0<x) (hv:x<a.v):HasDerivAt (a.excess c t) (-c*(a.turnW x).pace*a.excess c t x) x:=by
  have h:=((((((hasDerivAt_id' x).sub_const 1).fun_add (a.dsideW hx hv)).sub_const a.w).const_mul (-c*a.q)).exp).const_mul (a.σ t)
  apply h.congr_deriv
  unfold excess pace
  rw [show (a.turnW x).q=a.q from rfl];ring
theorem drate (x:ℝ):HasDerivAt a.wk (2*(1+a.q)*x-a.q*(a.u+a.v)) x:=by
  have h:=hasDerivAt_id' x
  refine ((((h.fun_pow 2).const_mul (1+a.q)).fun_sub (h.const_mul (a.q*(a.u+a.v)))).sub_const _).congr_deriv ?_
  ring
theorem dslideW (hx:0<x) (hv:x<a.v):
    HasDerivAt (a.slideW c t) ((a.turnW x).fall (a.slideW c t x) (c*x)/x) x:=by
  refine (((a.dexcess c t hx hv).fun_sub (a.drate x)).div ((hasDerivAt_id' x).fun_pow 2)
    (pow_ne_zero _ hx.ne')).congr_deriv ?_
  rw [fall,a.colour c t hx]
  unfold slideW
  rw [show (a.turnW x).q=a.q from rfl,show (a.turnW x).u=a.u/x from rfl,show (a.turnW x).v=a.v/x from rfl]
  field_simp;ring
theorem dsail (hx:0<x) (hv:x<a.v):
    HasDerivAt (out ∘ a.passW c t) (x⁻¹ • (a.turnW x).oar (a.slideW c t x) (c*x)) x:=by
  let b:=a.turnW x
  have ht:=a.dslideW c t hx hv
  have du:HasDerivAt (fun r=>(a.turnW r).u) (-b.u/x) x:=by
    refine ((hasDerivAt_const x a.u).div (hasDerivAt_id' x) hx.ne').congr_deriv ?_
    change _= -(a.u/x)/x;field_simp;ring
  have dv:HasDerivAt (fun r=>(a.turnW r).v) (-b.v/x) x:=by
    refine ((hasDerivAt_const x a.v).div (hasDerivAt_id' x) hx.ne').congr_deriv ?_
    change _= -(a.v/x)/x;field_simp;ring
  have dw:HasDerivAt (fun r=>(a.turnW r).w) ((b.wheel-b.w)/x) x:=by
    refine ((a.dsideW hx hv).div (hasDerivAt_id' x) hx.ne').congr_deriv ?_
    change _=((a.turnW x).wheel-a.sideW x/x)/x;field_simp
  have hq:a.q=b.q:=rfl
  have hd:HasDerivAt (fun r=>(a.turnW r).Δ) (b.dΔ/x) x:=by
    refine ((((du.const_sub 1).const_mul a.q).fun_mul (dv.const_sub 1)).fun_mul (dw.const_sub 1)).congr_deriv ?_
    unfold dΔ;rw [hq];dsimp only [b];ring
  have hb:HasDerivAt (fun r=>(a.turnW r).B) (b.dB/x) x:=by
    refine (((((du.const_add 1).fun_add dv).fun_add dw).const_mul a.q).const_sub (1+2*a.q)).congr_deriv ?_
    unfold dB;rw [hq];ring
  have hh:HasDerivAt (fun r=>(a.turnW r).C) (b.dC/x) x:=by
    refine (((du.const_mul a.q).fun_mul dv).fun_mul dw).congr_deriv ?_
    unfold dC;rw [hq];dsimp only [b];ring
  apply hasDerivAt_pi.mpr
  intro i;fin_cases i <;> simp [out,passW,F,oar]
  all_goals first
    | exact hasDerivAt_const _ _
    | exact ht.congr_deriv (by ring)
    | exact ((ht.const_sub (-1)).fun_sub hd).congr_deriv (by dsimp only [b];ring)
    | exact (hb.fun_add ht).congr_deriv (by dsimp only [b];ring)
    | exact hh.congr_deriv (by dsimp only [b];ring)
theorem dsafe (i:ℝ) (hv:i<a.v) (hx:x∈Icc 0 (i-1)):
    HasDerivAt (out ∘ a.safeW c i t) ((1+x)⁻¹ • (a.turnW (1+x)).oar (a.slideW c t (1+x)) (c*(1+x))) x:=by
  have hl:1/2<1+x:=by linarith only [hx.1]
  have hu:1+x<(i+a.v)/2:=by linarith only [hx.2,hv]
  have he:out ∘ a.safeW c i t =ᶠ[𝓝 x] (out ∘ a.passW c t) ∘ fun r=>1+r:=by
    filter_upwards [((continuous_const.add continuous_id).tendsto x).eventually (Ioo_mem_nhds hl hu)] with u h
    exact congrArg out (a.coincide c i t h.1 h.2)
  have hh:=a.dsail c t (show 0<1+x by linarith only [hl]) (show 1+x<a.v by linarith only [hu,hv])
  simpa using (hh.scomp x ((hasDerivAt_id' x).const_add 1)).congr_of_eventuallyEq he
end Sheet
end Chambers.Sct.Inlet
