import LagoonCredit261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon.Keel
variable (X:Keel) (u:Plane)
def vdot (x:ℝ):=(1+x^2-3*(u.1*x+u.2))/X.der x
def rudder:Keel:=((0,1),(X.vdot u X.z,u.1))
def row(t:ℝ):=X+t • X.rudder u
def dp (x:ℝ):=((2*x-X.d)*X.vdot u x-x+u.1)*X.rayD x-X.rad x*(x+X.d*X.vdot u x)
def force (x:ℝ):=X.A*x^2-(X.C+X.d)*x+X.B+X.rayD x*(u.1*x+u.2)
def fdot (x:ℝ):=2*X.A*x-(X.C+X.d)+X.d*(u.1*x+u.2)+X.rayD x*u.1
theorem main (hn:X.der x≠0) (ht:X.base.cubic x=0):
    X.der x*X.dp u x=X.der x*X.fdot u x -2*(3*x-X.d)*X.force u x:=by
  rw [X.cubic] at ht
  have he:X.force u x=(1+x^2)*X.rad x+X.rayD x*(u.1*x+u.2):=by
    unfold force A rad;linear_combination -x*ht
  have hf:X.fdot u x=(2*x-X.d)*(1+x^2)-x*(X.rayD x+X.rad x)+X.d*(u.1*x+u.2)+X.rayD x*u.1:=by
    unfold fdot A rayD rad;linear_combination -ht
  rw [he,hf,dp,vdot]
  field_simp
  rw [X.degree x];ring
theorem tilt (hn:X.der X.z≠0):X.slope (X.rudder u) 0=Hold.E u:=by
  have he:X.vdot u X.z*X.der X.z=1+X.z^2-3*(u.1*X.z+u.2):=div_mul_cancel₀ _ hn
  have hv:X.speed (X.rudder u) 0=3*u.2:=by
    unfold speed rudder der κ d z B at *;dsimp at *;linear_combination -he
  rw [slope,hv];simp [Hold.E,rudder,κ,d,B]
@[simp] theorem row₀:X.row u 0=X:=by simp [row]
@[simp] theorem rowκ (t:ℝ):(X.row u t).κ=X.κ:=by simp [row,rudder,κ]
@[simp] theorem rowd (t:ℝ):(X.row u t).d=X.d+t:=by simp [row,rudder,d]
theorem dr:HasDerivAt (X.row u) (X.rudder u) 0:=by
  unfold row
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (X.rudder u)).const_add X
theorem dc (hn:X.der X.z≠0):HasDerivAt (fun t=>(X.row u t).C) (3*u.2-1) 0:=by
  have hr:=X.dr u
  have hk:HasDerivAt (fun t=>(X.row u t).κ) 0 0:=hr.fst.fst
  have hb:HasDerivAt (fun t=>(X.row u t).B) u.1 0:=hr.snd.snd
  have hd:HasDerivAt (fun t=>(X.row u t).d) 1 0:=hr.fst.snd
  have hz:HasDerivAt (fun t=>(X.row u t).z) (X.vdot u X.z) 0:=hr.snd.fst
  have he:X.vdot u X.z*X.der X.z=1+X.z^2-3*(u.1*X.z+u.2):=div_mul_cancel₀ _ hn
  refine (hz.fun_mul (((hk.fun_sub (hb.const_mul 3)).fun_add (hd.fun_mul hz)).fun_sub (hz.fun_pow 2))).congr_deriv ?_
  simp only [row₀];unfold der at he;linear_combination -he
theorem dcost {v:ℝ→ℝ} (hv:HasDerivAt v (X.vdot u (v 0)) 0) (hg:X.rayD (v 0)≠0):
    HasDerivAt (fun t=>(X.row u t).cost (v t)) (X.dp u (v 0)/(X.rayD (v 0))^2) 0:=by
  have hr:=X.dr u
  have hk:HasDerivAt (fun t=>(X.row u t).κ) 0 0:=hr.fst.fst
  have hb:HasDerivAt (fun t=>(X.row u t).B) u.1 0:=hr.snd.snd
  have hd:HasDerivAt (fun t=>(X.row u t).d) 1 0:=hr.fst.snd
  have he: (X.row u 0).d*v 0-(X.row u 0).κ≠0:=by rw [row₀];exact hg
  refine ((((hv.fun_pow 2).fun_sub (hd.fun_mul hv)).fun_add hb).fun_div ((hd.fun_mul hv).fun_sub hk) he).congr_deriv ?_
  simp only [row₀];unfold dp rayD rad;ring
theorem droot {v:ℝ→ℝ} (hdv:DifferentiableAt ℝ v 0) (hd₀:X.der X.z≠0)
    (hg:X.der (v 0)≠0) (he:∀ᶠ t in 𝓝 (0:ℝ),(X.row u t).base.cubic (v t)=0):
    HasDerivAt v (X.vdot u (v 0)) 0:=by
  have hr:=X.dr u
  have hk:HasDerivAt (fun t=>(X.row u t).κ) 0 0:=hr.fst.fst
  have hb:HasDerivAt (fun t=>(X.row u t).B) u.1 0:=hr.snd.snd
  have hd:HasDerivAt (fun t=>(X.row u t).d) 1 0:=hr.fst.snd
  have hv:=hdv.hasDerivAt
  have hh:=((((hv.fun_pow 3).fun_sub (hd.fun_mul (hv.fun_pow 2))).fun_add (((hb.const_mul 3).fun_sub hk).fun_mul hv)).fun_add (X.dc u hd₀))
  have hj: (fun t=>(v t)^3-(X.row u t).d*(v t)^2+(3*(X.row u t).B-(X.row u t).κ)*v t+(X.row u t).C) =ᶠ[𝓝 0] fun _=>0:=by
    filter_upwards [he] with t ht;exact ((X.row u t).cubic _).symm.trans ht
  have ht:=hh.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq hj)
  simp only [row₀] at ht
  refine hv.congr_deriv ((eq_div_iff hg).mpr ?_)
  unfold der;linear_combination ht
variable {X}
theorem North.dγ (h:X.North):HasDerivAt (fun t=>(X.row u t).γ) (X.vdot u ((X.row u 0).γ)) 0:=by
  have hm:(X.row u 0).arena≠0:=by rw [row₀];exact h.disc.ne'
  have hr: DifferentiableAt ℝ (fun t=>(X.row u t).arena) 0:=by unfold arena widthP κ Keel.d B z row;fun_prop
  have he: DifferentiableAt ℝ (fun t=>(X.row u t).γ) 0:=by
    have hd: DifferentiableAt ℝ (fun t=>(X.row u t).d-(X.row u t).z) 0:=by unfold Keel.d z row;fun_prop
    exact (hd.add (hr.sqrt hm)).div_const 2
  apply X.droot u he h.dz.ne' (by rw [row₀];exact h.dg.ne')
  filter_upwards [hr.continuousAt.eventually_const_lt (show 0<(X.row u 0).arena by rw [row₀];exact h.disc)] with t ht
  rw [linear _ ht.le,sub_self,mul_zero]
end Lagoon.Keel
end Chambers.Sct.Inlet
