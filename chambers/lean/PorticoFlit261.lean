import PorticoTwig261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Sprig
variable {Z Y:Plane→ℝ} {X:ℝ→ℝ} {d:Coeff} {u z:Data}
variable {b:SetUp} {r a e:ℝ}
def core (r a e:ℝ) (p:Plane):=a*(axis r p)^2+e*p.2^2
def Axis (Z:Plane→ℝ) (b:SetUp) (t r a e:ℝ):=
  axis t (knot b)=0 ∧ ∀p,flux (F b) (D b) Z p=(axis t p)^2*core r a e p
lemma core_pos (ha:0<a) (he:0<e) (hn:p≠0):0<core r a e p:=by
  unfold core
  by_cases hh:p.2=0
  · have hq:p.1≠0:=fun hp=>hn (Prod.ext hp hh)
    rw [axis,hh,mul_zero,sub_zero];positivity
  positivity
def dot (b:SetUp) (z:Plane×Plane):=z.2.1 • knot b+z.2.2 • z.1
lemma Axis.zero (h:Axis Z b t r a e) (hv:vel (F b) (knot b)=0) (hn:tr (F b) (knot b)≠0):Z (knot b)=0:=by
  have ht:=h.2 (knot b)
  simp only [flux,hv,map_zero,h.1,zero_pow (by decide:2≠0),zero_mul,wedge,Prod.fst_zero,Prod.snd_zero,mul_zero,sub_zero,zero_add] at ht
  exact (mul_eq_zero.mp ht).resolve_left hn
lemma axis_add:axis t (p+x • v)=axis t p+x*axis t v:=by simp [axis];ring
lemma Axis.raw (h:Axis Z b t r a e) (hv:vel (F b) (knot b)=0) (hz:Z (knot b)=0) (hh:Stem Z):
    ∀v,raw Z b v=0:=by
  intro v
  obtain ⟨_,_,_,hk⟩:=hh.form hv hz v
  rw [hk.raw]
  simp only [Xray,h.2,axis_add,h.1,zero_add,core]
  simp;ring
lemma Axis.project (h:Axis Z b t r a e) (z:Plane×Plane):
    project Z b z=(axis t z.1)^2*core r a e (dot b z):=by
  unfold Sprig.project beam high low A
  simp only [Xray,h.2,axis_add,h.1,zero_add,core]
  have hi:axis r (dot b z)=z.2.1*axis r (knot b)+z.2.2*axis r z.1:=by simp [dot,axis];ring
  rw [hi];simp [dot];ring
def vent (Z:Plane→ℝ) (b:SetUp) (t e:ℝ):=Z+tilt (F b) t (-e)
def correction (b:SetUp) (t:ℝ) (p:Plane):=(axis t (vel (F b) p))^2+
  axis t p*(axis t (act (jac (F b) p) (vel (F b) p))-tr (F b) p*axis t (vel (F b) p))
lemma augment (h:Stem Z):flux (F b) (D b) (vent Z b t e) p=flux (F b) (D b) Z p+e*correction b t p:=by
  unfold vent flux
  rw [fderiv_add (h.diff _) (skew.diff _),add_apply,tilt_D,Pi.add_apply]
  unfold tilt correction;ring
lemma retain (h:Stem Z) (hk:Axis Z b t r a e) (hv:vel (F b) (knot b)=0) (hz:Z (knot b)=0):
    adjust (vent Z b t x) b=vent Z b t x:=by
  apply same
  · simp [vent,tilt,hk.1,hz]
  intro v
  have he:=hk.raw hv hz h v
  unfold raw vent;rw [fderiv_add (h.diff _) (skew.diff _),add_apply,add_apply,tilt_D,tilt_D,hk.1,hv]
  simpa only [show axis t 0=0 by simp [axis],mul_zero,zero_mul,add_zero,raw] using he
def clear (b:SetUp) (t:ℝ) (q:Plane×Plane):=beam (fun s=>correction b t (knot b+s • q.1)) q.2
lemma updated (h:Stem Z) (q:Plane×Plane):project (vent Z b t x) b q=project Z b q+x*clear b t q:=by
  simp only [project,clear,Xray,beam,high,low,A,augment h];ring
lemma cleanup (hv:axis t v=0) (hk:axis t (knot b)=0)
    (hm:∀p,axis t p=0→axis t (vel (F b) p)=a*p.2*(p.2-(knot b).2)):
    clear b t (v,p)=a^2*v.2^2*(dot b (v,p)).2^2:=by
  have h (s:ℝ):correction b t (knot b+s • v)=a^2*((knot b).2+s*v.2)^2*(s*v.2)^2:=by
    have hu:axis t (knot b+s • v)=0:=by rw [axis_add,hv,hk,mul_zero,add_zero]
    rw [correction,hm _ hu,hu,zero_mul,add_zero];simp;ring
  simp only [clear,beam,high,low,A,h]
  simp [dot];ring
end Sprig
end Chambers.Portico
