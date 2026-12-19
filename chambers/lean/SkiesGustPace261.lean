import SkiesGustGear261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave.Tide
open Chambers.Affine Trine Wheel
variable {p C s h z u:ℝ} {x y:Box}
variable {e:Bool} {q:Plane} {P:ℝ→Space} {f:Coeff} {a n:ℝ}
def vec (p C:ℝ) (x y:Box) (h z u n:ℝ):Plane:=
  Dxy C z (u/J x y z) (-n*C*u)
    (n*C*((W p y z u+h*u)/(1+z)+u^2/J x y z*J' x y z)/J x y z)
def path (e:Bool) (C:ℝ) (x y:Box) (P:ℝ→Space):=out e C x y ∘ affine ∘ P
def pace (e:Bool) (p C:ℝ) (x y:Box) (h:ℝ) (P:ℝ→Space) (u:ℝ):=
  let q:=rad e C (affine (P u))
  vec p C x y h q.1 q.2 (dir e*(P u).2)
namespace Twin
variable (v:Twin p x y)
include v
theorem rate (hc:0<C) (hg:Trajectory (flag e (g p C y h)) P) (hp:0<(P a).2) (hq:affine (P a)∈zone e C y):
    HasDerivAt (path e C x y P) (pace e p C x y h P a) a:=by
  let Q:=face e ∘ affine ∘ P
  let z:=Z C (Q a)
  let u:=Wave.speed C (Q a)
  let n:=dir e*(P a).2
  have hz:0<1+z:=xpos hq.1
  have h₀: -1≤z:=by linarith only [hz]
  have hj:=v.pos h₀
  have he:Q a=xy C z u:=(decode hc hq.1).symm
  have hh:HasDerivAt Q (- -n • vel (g p C y h) (Q a)) a:=by rw [neg_neg];exact walkD hg hp
  rw [he,formula v.now hc hz] at hh
  obtain ⟨hZ,hU⟩:=entry hc hz he hh
  have hJ:HasDerivAt (J x y ∘ (Z C ∘ Q)) (J' x y z*(-n*C*u)) a:=(v.deriv h₀).comp a hZ
  have hd:HasDerivAt (fun t=>Wave.speed C (Q t)/J x y (Z C (Q t)))
      (n*C*((W p y z u+h*u)/(1+z)+u^2/J x y z*J' x y z)/J x y z) a:=by
    apply (hU.div hJ hj.ne').congr_deriv
    change ((- -n*C*(W p y z u+h*u)/(1+z))*J x y z-u*(J' x y z*(-n*C*u)))/J x y z^2=_
    field_simp;ring
  exact Wave.exit (A:=Z C ∘ Q) (B:=fun t=>Wave.speed C (Q t)/J x y (Z C (Q t))) (t:=a) hc hz hZ hd
theorem flux (hc:0<C) (hz:0<1+z):
    wedge (vel (g p C x s) (xy C z (u/J x y z))) (vec p C x y h z u n)=
      n*C^2*(u/J x y z)^2*compare p x y s h z (u/J x y z)/(1+z)^4:=by
  have hp: -1≤z:=by linarith only [hz]
  have hj:=v.pos hp
  rw [formula v.old hc hz]
  unfold wedge vec compare W Dxy Wave.flow
  rw [v.force hp];dsimp;field_simp;ring
theorem pace_c (hc:0<C) (hg:ContinuousAt (affine ∘ P) a) (hp:ContinuousAt P a)
    (hq:affine (P a)∈zone e C y):ContinuousAt (pace e p C x y h P) a:=by
  let q:=rad e C ∘ affine ∘ P
  have hq':ContinuousAt q a:=((wall hq.1).comp (smooth e).continuousAt).comp (f:=affine ∘ P) hg
  have hz:0<1+(q a).1:=xpos hq.1
  have ht: -1≤(q a).1:=by linarith only [hz]
  have h₁:ContinuousAt (J x y) (q a).1:=(v.deriv ht).continuousAt
  have hj:=v.pos ht
  have hu:=v.cell ht
  have h₂:ContinuousAt (J' x y) (q a).1:=by unfold J';fun_prop (disch:=positivity)
  change ContinuousAt (fun u=>vec p C x y h (q u).1 (q u).2 (dir e*(P u).2)) a
  unfold vec Dxy W Wave.f d G
  fun_prop (disch:=positivity)
end Twin
end Chambers.Skies.Median.Coast.Wave.Tide