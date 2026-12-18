import SctCutSpace261

/-! A positive local function decreasing at a
    weak attractor, uniformly in the parameters.
    The remainder in the derivative is quintic. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Cut
variable (P : Base)

def e3 (p : Plane) := -2*(P.a+2*P.b)*p.1^3/3-2*P.b*p.1*p.2^2-2*P.h*p.2^3/3
def q₁ := (P.a^2+3*P.a*P.b-P.a+2*P.b^2-P.b-P.d*P.h)/2
def q₂ := P.first/4
def q₃ := P.a*P.b+2*P.b^2-P.b-P.d*P.h
def q₄ := 2*P.b*P.d-P.first/4
def e4 (p : Plane) := q₁ P*p.1^4+q₂ P*p.1^3*p.2+q₃ P*p.1^2*p.2^2+q₄ P*p.1*p.2^3
def a4 (p u : Plane) :=
  (4*q₁ P*p.1^3+3*q₂ P*p.1^2*p.2+2*q₃ P*p.1*p.2^2+q₄ P*p.2^3)*u.1 +
  (q₂ P*p.1^3+2*q₃ P*p.1^2*p.2+3*q₄ P*p.1*p.2^2)*u.2
def a3 (p u : Plane) :=
  -2*((P.a+2*P.b)*p.1^2+P.b*p.2^2)*u.1-2*(2*P.b*p.1*p.2+P.h*p.2^2)*u.2
def e5 (p : Plane) := a4 P p (hom P.W p 0)
def energy (p : Plane) := Affine.sq p+e3 P p+e4 P p
def cooling (p : Plane) := q₂ P*(Affine.sq p)^2+e5 P p
def normalized (x : (Base×ℝ)×Plane) :=
  Affine.sq x.2+x.1.2*e3 x.1.1 x.2+x.1.2^2*e4 x.1.1 x.2
def normalized' (x : (Base×ℝ)×Plane) :=
  q₂ x.1.1*(Affine.sq x.2)^2+x.1.2*e5 x.1.1 x.2

theorem normalized_eq (p : Plane) (t : ℝ) :
    energy P (t • p)=t^2*normalized ((P,t),p) := by
  simp only [energy,e3,e4,normalized,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Affine.sq];ring
theorem normalized'_eq (p : Plane) (t : ℝ) :
    cooling P (t • p)=t^4*normalized' ((P,t),p) := by
  simp only [cooling,e5,a4,hom,normalized',Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Affine.sq];ring

theorem cenergy : Continuous (energy P) := by unfold energy e3 e4 Affine.sq;fun_prop
theorem cnormal : Continuous normalized := by
  have :=Base.cont_first
  unfold normalized e3 e4 q₁ q₂ q₃ q₄ Base.d Base.a Base.b Base.h Affine.sq;fun_prop
theorem cnormal' : Continuous normalized' := by
  have :=Base.cont_first;have:=Base.contW
  unfold normalized' e5 a4 hom q₁ q₂ q₃ q₄ Base.d Base.a Base.b Base.h Affine.sq;fun_prop

variable {x : ℝ → Plane} {s k : ℝ} {p : Plane}
theorem rate3 (h : HasDerivAt x p s) : HasDerivAt (e3 P ∘ x) (a3 P (x s) p) s := by
  have hx : HasDerivAt (fun t=>(x t).1) p.1 s:=h.fst
  have hy : HasDerivAt (fun t=>(x t).2) p.2 s:=h.snd
  apply (((((hx.pow 3).const_mul _).div_const _).sub ((hx.const_mul _).mul (hy.pow 2))).sub
    (((hy.pow 3).const_mul _).div_const _)).congr_deriv
  simp [a3];ring

theorem rate4 (h : HasDerivAt x p s) : HasDerivAt (e4 P ∘ x) (a4 P (x s) p) s := by
  have hx : HasDerivAt (fun t=>(x t).1) p.1 s:=h.fst
  have hy : HasDerivAt (fun t=>(x t).2) p.2 s:=h.snd
  apply (((((hx.pow 4).const_mul _).add (((hx.pow 3).const_mul _).mul hy)).add
    (((hx.pow 2).const_mul _).mul (hy.pow 2))).add ((hx.const_mul _).mul (hy.pow 3))).congr_deriv
  simp [a4];ring

set_option maxHeartbeats 900000 in
theorem cool_rate (h : HasDerivAt x (k • vel P.W (x s)) s) :
    HasDerivAt (energy P ∘ x) (k*cooling P (x s)) s := by
  apply (((radial_rate h).add (rate3 P h)).add (rate4 P h)).congr_deriv
  simp [a3,a4,cooling,e5,q₁,q₂,q₃,q₄,Affine.sq,SecWeak.D,Base.first,SecWeak.ell,Base.W,SecWeak.S,vel,hom]
  ring

end Chambers.Sct.Cut