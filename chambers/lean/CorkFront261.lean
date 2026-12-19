import CorkWeak261
import ShiftSafe261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet.Bowing
def frontMat (a:Sheet) (r:ℝ):Matrix2:=((a.u,-1),(r,-1))
def fore (a:Sheet) (r d:ℝ):Coeff:=![0,0,-a.q*n a,0,a.q*(a.u-m a),a.q*(r-m a),
    0,1-a.u,1-r-d*(r-a.u)+a.q*n a,-a.u,-r-a.u-a.q*(a.u-m a),-r-a.q*(r-m a)]
def port (a:Sheet) (r d:ℝ):=reverse (seek a r d 0)
variable {a:Sheet} {r d:ℝ} (h:a.Side) (hr:a.u<r)
theorem forward_direct (hr:a.u<r):0<determinant (frontMat a r):=by simp [frontMat,determinant,wedge];linarith only [hr]
theorem ahead (hr:a.u<r) (d:ℝ):Pushes (frontMat a r) 0 (fore a r d) (port a r d):=by
  apply Binest.push_vel (forward_direct hr).ne'
  intro p;ext <;>simp [act,frontMat,vel,hom,fore,port,reverse,reflect,seek]<;>ring
theorem rearwards (a:Sheet) (r d:ℝ):Rail.Shift (fore a r d) (fore a r 0) (d*(r-a.u)):=by
  intro p;ext <;>simp [vel,hom,fore]<;>ring
theorem peg (a:Sheet) (r d:ℝ):vel (fore a r d) 0=0 ∧ det (fore a r d) 0=a.Δ ∧
    tr (fore a r d) 0=rad a-r-(r-a.u)*d:=by
  simp [vel,hom,tr,det,fore,rad,r₀,Δ,n];constructor <;>ring
theorem spin (h:a.Side) (hv:(rad a-r-(r-a.u)*d)^2<4*a.Δ):Rotor (fore a r d):=by
  have he:=peg a r d
  have hf:Node.Focus (jac (fore a r d) 0):=by rw [Node.Focus,trace_jac,determinant_jac,he.2.1,he.2.2];exact hv
  refine ⟨he.1,fun _ hn=>pos_of_mul_pos_right (hf.sign hn) ?_⟩
  simp [jac,fore];linarith only [h.un]
include h hr
theorem fore_axis (d:ℝ) (p:Plane) (he:vel (fore a r d) p=0) (hy:p.2=0):0≤det (fore a r d) p:=by
  let z:=flipY (act (frontMat a r) p)
  have hw:vel (seek a r d 0) z=0:=(Hold.reverse_zero _ _).mp (by
    rw [show flipY z=act (frontMat a r) p+0 by simp [z,flipY_twice]]
    change vel (port a r d) _=0
    rw [(ahead hr d).forward,he,act_zero])
  have hs:sc a z=0:=by simp [sc,z,frontMat,act,flipY,hy]
  rw [←((ahead hr d).eigenvalues p).2,add_zero,port,←flipY_twice (act (frontMat a r) p),Hold.reverse_area]
  change 0≤det (seek a r d 0) z
  rcases two r d 0 h hw hs with hh|hh <;> rw [hh]
  · rw [(center ..).2.1];exact h.good.pos.le
  exact (live _ _ _ h).le
def contour (hn:r≠m a) (d:ℝ):Rail (fore a r d):=by
  have hv:=sub_pos.mpr (bound h).1
  let A:=(r-m a)/(m a-a.u)
  let B:=n a/(m a-a.u)
  let C:=a.q*(m a-a.u)
  have hc:0<C:=mul_pos h.good.1.1 hv
  have he(p:Plane):(vel (fore a r d) p).1= -C*p.2*(p.1+B-A*p.2):=by
    simp [vel,hom,fore,A,B,C];field_simp;ring
  refine ⟨A,B,C,div_ne_zero (sub_ne_zero.mpr hn) hv.ne',div_pos (bound h).2.2 hv,hc,he,?_⟩
  intro p hz hd
  have hi:=he p;rw [hz,Prod.fst_zero] at hi
  have hk:p.2≠0:=fun e=>hd.not_ge (fore_axis h hr d p hz e)
  exact (mul_eq_zero.mp hi.symm).resolve_left (mul_ne_zero (neg_ne_zero.mpr hc.ne') hk)
end Sheet.Bowing
end Chambers.Sct.Inlet
