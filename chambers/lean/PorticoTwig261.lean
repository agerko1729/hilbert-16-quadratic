import PorticoRoot261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Sprig
variable {Z Y:Plane→ℝ} {X:ℝ→ℝ} {d:Coeff} {u z:Data}
variable {b:SetUp}
def Xray (Z:Plane→ℝ) (b:SetUp) (v:Plane) (s:ℝ):=flux (F b) (D b) Z (knot b+s • v)
def Form (X:ℝ→ℝ) (a b c d:ℝ):=∀t,X t=t*a+t^2*(b+t*c+t^2*d)
lemma Stem.form (h:Stem Z) (he:vel (F b) (knot b)=0) (hz:Z (knot b)=0) (v:Plane):
    ∃x y z,Form (Xray Z b v) (raw Z b v) x y z:=by
  let k:=knot b
  let j:=act (jac (F b) k) v
  let l:=act (jac (D b) k) v
  let m:=hom (F b) v 0
  let n:=hom (D b) v 0
  let i:=vel (D b) k
  let r:=tr (F b) k
  let s:=tr (F b) v-tr (F b) 0
  let V:=fun t:ℝ=>Z (k+t • v)
  let G:=fun w (t:ℝ)=>fderiv ℝ Z (k+t • v) w
  let a:=fderiv ℝ Z k v
  let c:=A V-a
  refine ⟨wedge i m+wedge l j+r*B V+s*a-A (G j)-G m 0,
    wedge l m+wedge n j+r*c+s*B V-B (G j)-A (G m),wedge n m+s*c-B (G m),?_⟩
  intro t
  have hy:tr (F b) (k+t • v)=r+t*s:=by unfold r s;simp [tr];ring
  have ht:V t=t*a+t^2*B V+t^3*c:=by
    have hh:=h.value k v t
    change V t=V 0+t*a+t^2*B V+t^3*c at hh
    rwa [show V 0=0 by simpa only [V,zero_smul,add_zero] using hz,zero_add] at hh
  have hu (w):G w t=G w 0+t*A (G w)+t^2*B (G w):=h.slope k v w t
  have hv:raw Z b v=wedge i j+r*a-G j 0:=by simp only [raw,G,zero_smul,add_zero];rfl
  unfold Xray flux
  rw [parameter,parameter,he,zero_add,map_smul,map_add,map_smul,hy,hv]
  change wedge (i+t • (l+t • n)) (t • (j+t • m))+(r+t*s)*V t-t*(G j t+t*G m t)=_
  rw [ht,hu,hu];simp only [wedge,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul];ring
def low (X:ℝ→ℝ):=(X 1+X (-1))/2
def high (X:ℝ→ℝ):=(X 2-8*A X-4*low X)/12
def beam (X:ℝ→ℝ) (p:Plane):=(low X-high X)*p.1^2+A X*p.1*p.2+high X*p.2^2
variable {a c d' e:ℝ}
lemma Form.raw (h:Form X a c d' e):a=(8*(X 1-X (-1))-X 2+X (-2))/12:=by
  rw [h 1,h (-1),h 2,h (-2)];ring
lemma Form.beam (h:Form X 0 c d' e):beam X p=c*p.1^2+d'*p.1*p.2+e*p.2^2:=by
  unfold Sprig.beam high low A;rw [h 1,h (-1),h 2];ring
def project (Z:Plane→ℝ) (b:SetUp) (z:Plane×Plane):=beam (Xray Z b z.1) z.2
lemma selected (h:Stem Z) (hb:det (F b) (knot b)≠0) (he:vel (F b) (knot b)=0)
    (hp:0<p.1) (hq:0<p.2) (hv:0<project (adjust Z b) b (v,p)):
    0<flux (F b) (D b) (adjust Z b) (knot b+(p.2/p.1) • v):=by
  obtain ⟨x,y,z,hh⟩:=h.adjusted.form he zero v
  rw [adjugate h hb] at hh
  rw [project,hh.beam] at hv
  have hi:0<(p.2/p.1)^2*((x*p.1^2+y*p.1*p.2+z*p.2^2)/p.1^2):=by positivity
  change 0<Xray _ _ _ _
  rw [hh _,show (p.2/p.1)*0+(p.2/p.1)^2*(x+p.2/p.1*y+(p.2/p.1)^2*z)=
    (p.2/p.1)^2*((x*p.1^2+y*p.1*p.2+z*p.2^2)/p.1^2) by field_simp;ring];exact hi
lemma Stem.cp (h:Stem Z) (hb:det (F b) (knot b)≠0) (p:Plane×Plane):
    ContinuousAt (fun q:SetUp×(Plane×Plane)=>project (adjust Z q.1) q.1 q.2) (b,p):=by
  have ht (s:ℝ):ContinuousAt (fun q:SetUp×(Plane×Plane)=>Xray (adjust Z q.1) q.1 q.2.1 s) (b,p):=by
    let G:=fun q:SetUp×(Plane×Plane)=>(q.1,knot q.1+s • q.2.1)
    have hG:Continuous G:=by unfold G knot;fun_prop
    have hd:=h.cont hb (knot b+s • p.1)
    have he:=hd.comp_of_eq (hG.continuousAt (x:=(b,p))) rfl
    exact he
  have h1:=ht 1;have h2:=ht 2;have h3:=ht (-1)
  have ha:ContinuousAt (fun q:SetUp×(Plane×Plane)=>A (Xray (adjust Z q.1) q.1 q.2.1)) (b,p):=(h1.sub h3).div_const _
  have he:ContinuousAt (fun q:SetUp×(Plane×Plane)=>low (Xray (adjust Z q.1) q.1 q.2.1)) (b,p):=(h1.add h3).div_const _
  have hj:ContinuousAt (fun q:SetUp×(Plane×Plane)=>high (Xray (adjust Z q.1) q.1 q.2.1)) (b,p):=
    ((h2.sub (continuousAt_const.mul ha)).sub (continuousAt_const.mul he)).div_const _
  have hx:ContinuousAt (fun q:SetUp×(Plane×Plane)=>q.2.2.1) (b,p):=by fun_prop
  have hy:ContinuousAt (fun q:SetUp×(Plane×Plane)=>q.2.2.2) (b,p):=by fun_prop
  exact (((he.sub hj).mul (hx.pow 2)).add ((ha.mul hx).mul hy)).add (hj.mul (hy.pow 2))
end Sprig
end Chambers.Portico
