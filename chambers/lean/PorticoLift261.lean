import PorticoTrap261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
variable {V:Plane→Plane} {d:Coeff}
def warp (V:Plane→Plane) (t:ℝ) (q:Plane):=q+t • V q
def drag (f:Coeff) (V:Plane→Plane) (p:Plane):=act (jac f p) (V p)-fderiv ℝ V p (vel f p)
def force (f d:Coeff) (V:Plane→Plane) (p:Plane):=vel d p+drag f V p
structure Lift (f d:Coeff) (K:Set Plane) (V:Plane→Plane):Prop where
  smooth:ContDiff ℝ 1 V
  cone:∀p q,(p,q)∈cone f K→0<wedge (force f d V p) q
  knot:∀p∈rim K,vel f p=0→wedge p (force f d V p)<0
abbrev Key:=ℝ×Coeff
def path (f:Coeff) (k:Key):=f-k.1 • k.2
def pull (f:Coeff) (V:Plane→Plane) (k:Key) (p:Plane):=vel k.2 p+act (jac f p) (V p)+k.1 • hom f (V p) 0
def guide (f:Coeff) (V:Plane→Plane) (k:Key) (p:Plane):=pull f V k p-fderiv ℝ V p (vel (path f k) p)
def before (f:Coeff) (V:Plane→Plane) (k:Key) (p:Plane):=
    wedge p (pull f V k p)+wedge (V p) (vel f (warp V k.1 p))
variable {k:Key}
@[simp] theorem start:path f (0,d)=f:=by simp [path]
@[simp] theorem stand:warp V 0 p=p:=by simp [warp]
@[simp] theorem initial:guide f V (0,d) p=force f d V p:=by simp [guide,pull,force,drag];abel
lemma pull_eq:vel (path f k) p=vel f (warp V k.1 p)-k.1 • pull f V k p:=by
  ext <;> simp [path,warp,pull,vel,hom,jac,act] <;> ring
lemma warp_eq (h:DifferentiableAt ℝ V p):fderiv ℝ (warp V t) p v=v+t • fderiv ℝ V p v:=by
  have hd:=((hasFDerivAt_id p).fun_add (h.hasFDerivAt.const_smul t)).fderiv
  change fderiv ℝ (warp V t) p=_ at hd
  rw [hd];rfl
lemma guide_eq (h:DifferentiableAt ℝ V p):fderiv ℝ (warp V k.1) p (vel (path f k) p)=
    vel f (warp V k.1 p)-k.1 • guide f V k p:=by
  rw [warp_eq h,guide,smul_sub];nth_rewrite 1 [pull_eq];abel
lemma before_eq:Wheel.spin (path f k) p=Wheel.spin f (warp V k.1 p)-k.1*before f V k p:=by
  unfold Wheel.spin;rw [pull_eq]
  unfold before;generalize vel f (warp V k.1 p)=w
  simp [warp,wedge];ring
namespace Lift
variable (h:Lift f d K V)
include h
theorem cp:Continuous (fun x:Key×Plane=>warp V x.1.1 x.2):=by have hc:=h.smooth.continuous;unfold warp;fun_prop
theorem cl:Continuous (fun x:Key×Plane=>pull f V x.1 x.2):=by have hc:=h.smooth.continuous;unfold pull vel hom jac act;fun_prop
theorem cg:Continuous (fun x:Key×Plane=>guide f V x.1 x.2):=by
  have hc:=h.smooth.continuous_fderiv one_ne_zero
  have hu:Continuous (fun x:Key×Plane=>vel (path f x.1) x.2):=by unfold path vel hom;fun_prop
  exact h.cl.sub ((hc.comp continuous_snd).clm_apply hu)
theorem cb:Continuous (fun x:Key×Plane=>before f V x.1 x.2):=by
  have hs:=h.smooth.continuous
  have hu:=h.cl
  have ha:Continuous (fun x:Key×Plane=>vel f (warp V x.1.1 x.2)):=(vel_D f).continuous.comp h.cp
  unfold before wedge;fun_prop
theorem at_knot (hp:p∈rim K) (ht:vel f p=0):before f V (0,d) p<0:=by
  have hv:=h.knot p hp ht
  simpa [before,pull,force,drag,ht,wedge] using hv
end Lift
end Chambers.Portico
