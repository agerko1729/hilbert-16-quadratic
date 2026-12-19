import SkiesJetMotion261

/-! Infinitesimal return comparison. All speeds are in the
variables X=1/y, Y=x+X. The change has outward sign. -/
open Set
noncomputable section
namespace Chambers.Skies.Median.Jet.Table
variable (P:Table) {x:ℝ}
def k:=P.p+1
def r:=2*P.p+3
def fire (x:ℝ):=P.k*P.pi x/x^2
def damp (x:ℝ):=P.r*(x-1)*(P.h-x)/x
def fireDot (x:ℝ):=P.k*P.pdot x/x^2
def dampDot (x:ℝ):=P.r*(x-1)*P.hdot/x
def dyn (z:Plane) : Plane:=(-z.1*z.2,P.fire z.1+P.damp z.1*z.2+P.k*z.2^2)
def divg (z:Plane):=P.damp z.1+(2*P.k-1)*z.2
def change (z:Plane) : Plane:=(0,-P.fireDot z.1-P.dampDot z.1*z.2)
def h₀ (x:ℝ):=P.k*(P.poly4 x-P.M*x^(-2*P.p))/x
def h₁ (x:ℝ):= -P.r*(P.roof x-x^(-P.p))
def h₂ (x:ℝ):=P.tau*x
def h₀' (x:ℝ):=(P.k*(P.slope4 x+2*P.p*P.M*x^(-2*P.p)/x)-P.h₀ x)/x
def h₁' (x:ℝ):= -P.r*(-P.p+2*P.eta*(x-1)+P.p*x^(-P.p)/x)
theorem df₀ : D P.h₀ P.h₀' := by
  intro x hx
  have hd:=Real.hasDerivAt_rpow_const (p:= -2*P.p) (.inl hx.ne')
  refine ((((P.differentiates x hx).sub (hd.const_mul P.M)).const_mul P.k).div
    (hasDerivAt_id' x) hx.ne').congr_deriv ?_
  rw [Real.rpow_sub_one hx.ne'];unfold h₀' h₀;dsimp;field_simp;ring
theorem df₁ : D P.h₁ P.h₁' := by
  intro x hx
  have h:=(hasDerivAt_id' x).sub_const 1
  have hh:=(((hasDerivAt_const x 1).sub (h.const_mul P.p)).add ((h.pow 2).const_mul P.eta))
  have hd:=Real.hasDerivAt_rpow_const (p:= -P.p) (.inl hx.ne')
  refine ((hh.sub hd).const_mul (-P.r)).congr_deriv ?_
  rw [Real.rpow_sub_one hx.ne'];unfold h₁';ring
theorem kpos : 0<P.k:=add_pos P.power zero_lt_one
theorem rpos : 0<P.r:=by unfold r;linarith only [P.power]
theorem residual (ht:P.h<P.A) (hx:0<x) :
    P.fire x*P.h₁ x-P.damp x*P.h₀ x=P.k*P.r*(x-1)*P.full.e₀ x/x:=by
  have he:=P.rest hx
  unfold damping at he
  have hj : P.G x*(-P.roof x+x^(-P.p))-(P.h-x)*(P.poly4 x-P.M*x^(-2*P.p))=x*P.full.e₀ x := by
    linear_combination he + P.division ht x
  unfold h₀ h₁ fire damp pi
  field_simp at hj ⊢
  linear_combination P.k*P.r*(x-1)*hj
theorem carry₁ (hx:0<x) :
    2*P.fire x*P.h₂ x-x*P.h₀' x-(2*P.k-1)*P.h₀ x=x*P.fireDot x:=by
  unfold fire fireDot h₂ h₀' h₀ k
  rw [P.velocity];field_simp;ring
theorem carry₂ (hx:0<x) :
    P.damp x*P.h₂ x-x*P.h₁' x-(P.k-1)*P.h₁ x=x*P.dampDot x:=by
  unfold damp dampDot h₂ h₁' h₁ roof hdot H Bump tau k;field_simp;ring
def wave (e:ℝ) (z:Plane):=P.h₀ z.1+(P.h₁ z.1-e*(z.1-1))*z.2+P.h₂ z.1*z.2^2
def step (e:ℝ) (z u:Plane):=
  (P.h₀' z.1+(P.h₁' z.1-e)*z.2+P.tau*z.2^2)*u.1+(P.h₁ z.1-e*(z.1-1)+2*P.h₂ z.1*z.2)*u.2
def help (z:Plane):=(z.1+P.p*(z.1-1))*z.2^2-(z.1-1)*P.fire z.1
def margin (x:ℝ):=P.k*P.r*(x-1)*P.full.e₀ x/x
theorem score (ht:P.h<P.A) (z:Plane) (hz:0<z.1) (e:ℝ) :
    Affine.wedge (P.change z) (P.dyn z)+P.step e z (P.dyn z)-P.divg z*P.wave e z=
      P.margin z.1+e*P.help z:=by
  unfold Affine.wedge change dyn step divg wave help margin;dsimp only
  have hk:P.k=P.p+1:=rfl
  have hh:P.h₂ z.1=P.tau*z.1:=rfl
  linear_combination P.residual ht hz + z.2*P.carry₁ hz + z.2^2*P.carry₂ hz +
    z.2^3*hh+e*(z.1-1)*z.2^2*hk
theorem margin_pos (hx:x∈Ioo 0 P.B) (he:x≠1) : 0<P.margin x := by
  unfold margin;rw [mul_assoc (P.k*P.r)]
  exact div_pos (mul_pos (mul_pos P.kpos P.rpos) (P.sign.around x hx he)) hx.1
end Chambers.Skies.Median.Jet.Table