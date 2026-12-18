import CrowdFirstPath261
import CrowdTransverse261
/-! Add a vertical linear coefficient and recenter the
zero-trace angle. Both the angular determinant and the
relative saddle determinant are unchanged. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd.Inject
open Chambers.Affine Wheel SecPair.Base
variable (P : SecPair.Base) (c t : ℝ)
def scale := Real.sqrt (1+P.x*c+P.u*c^2)
def next := make ((P.x+2*P.u*c)/scale P c) P.u ((P.r+(1-P.a)*c)/scale P c) P.a
def rail := 1-t+t*P.x/2
def cost := scale P c*rail P t+(1-(next P c).x/2)*(t+c*rail P t)
def rate := (t+c*rail P t)/cost P c t
def boost : Coeff := ![0,0,-1,0,1-P.a,-P.r*P.u,0,1,(1+P.u)*c,-1,P.d,-P.v]
def raised := leftPair (boost P c) (P.B t)
def lift : Matrix2 := ((1,0),(c*P.u,scale P c))

theorem start : next P 0=P := by simp [next,scale,make_self]
theorem xval : (next P c).x=(P.x+2*P.u*c)/scale P c := rfl
theorem rval : (next P c).r=(P.r+(1-P.a)*c)/scale P c := rfl
theorem aval : (next P c).a=P.a := make_a ..
theorem uval : (next P c).u=P.u := rfl
theorem dval : (next P c).d=(P.d+(1+2*P.u-P.a)*c)/scale P c := by
  unfold d;rw [xval,rval];ring
theorem vval : P.v=P.a+P.u+P.x*P.r-1 := by unfold a SecWeak.A;ring
theorem post : tr (raised P c t) (Wheel.peg 1)=tr (P.F t) (Wheel.peg 1)+(1+P.u)*c*rail P t := by
  rw [P.flow,←trace_jac,raised,Node.jac_left];simp [jac,trace,compose,act,B,boost,rail,Wheel.peg];ring
theorem anchor : vel (raised P c t) 0=0 := by
  rw [raised,SaddleForm.vel_left,show vel (boost P c) 0=0 by simp [vel,hom,boost],act_zero]

variable {P c t} (w : Lobe P)
include w

theorem square (c : ℝ) : 0<1+P.x*c+P.u*c^2 := by
  apply pos_of_mul_pos_right (a:=P.u) _ w.up.le
  nlinarith only [sq_nonneg (2*P.u*c+P.x),w.definite]
theorem scale_pos (c : ℝ) : 0<scale P c := Real.sqrt_pos.mpr (square w c)
theorem scale_eq (c : ℝ) : (scale P c)^2=1+P.x*c+P.u*c^2 := Real.sq_sqrt (square w c).le
theorem lifted (c : ℝ) : Lobe (next P c) := by
  refine ⟨?_,by rw [aval];exact w.peg,by rw [aval,uval];exact w.radial⟩
  rw [xval,uval,div_pow,div_lt_iff₀ (sq_pos_of_pos (scale_pos w c)),scale_eq w]
  nlinarith only [w.definite]
theorem continuous_next : Continuous (next P) := by
  have hs : Continuous (scale P) := by unfold scale;fun_prop
  have hn : ∀c,scale P c≠0 := fun c=>(scale_pos w c).ne'
  unfold next make;fun_prop (disch:=assumption)
theorem gain (hd : 0<P.d) (hc : 0≤c) : 0<(next P c).d := by
  rw [dval]
  exact div_pos (add_pos_of_pos_of_nonneg hd (mul_nonneg (by linarith only [w.up,w.radial]) hc)) (scale_pos w c)
theorem rail_pos (ht : t∈Ioo 0 P.stop) : 0<rail P t := by
  unfold rail
  linarith only [mul_pos ht.1 w.chigh,P.scale ht.2]
theorem cost_pos (hc : 0≤c) (ht : t∈Ioo 0 P.stop) : 0<cost P c t := by
  have h := lifted w c
  have hr : 0<1-(next P c).x/2 := by nlinarith only [h.definite,h.thin]
  exact add_pos (mul_pos (scale_pos w _) (rail_pos w ht))
    (mul_pos hr (add_pos_of_pos_of_nonneg ht.1 (mul_nonneg hc (rail_pos w ht).le)))
theorem rate_pos (hc : 0≤c) (ht : t∈Ioo 0 P.stop) : 0<rate P c t :=
  div_pos (add_pos_of_pos_of_nonneg ht.1 (mul_nonneg hc (rail_pos w ht).le)) (cost_pos w hc ht)

theorem awake (hr : 0<P.r) : ∃c≥(0:ℝ),0<(next P c).first := by
  let c:=2/P.u
  have hc : 0<c := div_pos (by norm_num) w.up
  have he : P.u*c=2 := mul_div_cancel₀ _ w.up.ne'
  have hp : -2<P.x := by nlinarith only [w.definite,w.thin]
  have hd : 0<(next P c).r := by
    rw [rval];exact div_pos (add_pos hr (mul_pos (by linarith only [w.radial,w.up]) hc)) (scale_pos w _)
  refine ⟨c,hc.le,(lifted w c).awake hd ?_ ?_⟩
  · rw [xval];exact (div_pos (by linarith only [hp,he]) (scale_pos w _)).le
  rw [uval,xval,div_pow,le_div_iff₀ (sq_pos_of_pos (scale_pos w _)),scale_eq w]
  nlinarith only [sq_nonneg (P.x+2),congrArg (P.x*·) he,congrArg (fun t:ℝ=>t^2) he,w.thin]
end Chambers.Fence.Crowd.Inject
