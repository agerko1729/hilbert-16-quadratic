import PorticoTwist261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Chart
variable (k:Chart f K) {z:ℝ→Plane} {u:ℝ→ℝ} (hz:History f K z u) (hl:Carrier f K)
variable {a b r:ℝ}
def mass (a b:ℝ):= -b/a
def primitive (a b:ℝ) (p:Plane):=k.gap b a p*(-k.gap a b p)^(mass a b)
lemma cmass (ha:0<a) (hb:b<0):0<mass a b:=div_pos (neg_pos.mpr hb) ha
lemma cprim (ha:0<a) (hb:b<0):Continuous (k.primitive a b):=
  k.cgap.mul ((Real.continuous_rpow_const (cmass ha hb).le).comp k.cgap.neg)
include hl hz in
lemma advance (h:k.Roots a b) (ha:0<a) (hb:b<0) (t:ℝ):HasDerivAt (k.primitive a b ∘ z)
    (-(1+mass a b)*u t*k.T*k.F (z t)*k.V (z t)*(-k.gap a b (z t))^(mass a b-1)) t:=by
  have hs:=neg_pos.mpr (k.inside hl h ha hb (hz.path t)).1
  let v:=mass a b
  have he:v*a= -b:=div_mul_cancel₀ _ ha.ne'
  have hv:k.gap a b (z t)+v*k.gap b a (z t)=(1+v)*k.V (z t):=by
    unfold gap
    have hh:=k.balanced h (z t)
    apply mul_left_cancel₀ ha.ne'
    linear_combination -hh-k.edge b a (z t)*he
  have h₁:= (k.rate hz hl h.symm t).fun_mul
    ((Real.hasDerivAt_rpow_const (p:=v) (.inl hs.ne')).comp t (k.rate hz hl h t).neg)
  apply h₁.congr_deriv
  have hh:(-k.gap a b (z t))^v= (-k.gap a b (z t))^(v-1)*(-k.gap a b (z t)):=by
    rw [Real.rpow_sub_one hs.ne',div_mul_cancel₀ _ hs.ne']
  simp only [comp_apply,Pi.neg_apply]
  rw [hh]
  change _= -(1+v)*u t*k.T*k.F (z t)*k.V (z t)*(-k.gap a b (z t))^(v-1)
  linear_combination -u t*(-k.gap a b (z t))^(v-1)*(k.T*k.F (z t)*hv+(k.Y (z t)-1)*k.gap a b (z t)*k.gap b a (z t)*he)

def restore (x:ℝ):=x^(-k.A)⁻¹
lemma crest:Continuous k.restore:=Real.continuous_rpow_const (inv_pos.mpr (neg_pos.mpr k.low)).le
lemma reinstated (h:0≤k.Y p):k.restore (k.R p)=k.Y p:=by
  unfold restore R radiate
  simp only [comp_apply,←Real.rpow_mul h,mul_inv_cancel₀ (neg_ne_zero.mpr k.low.ne),Real.rpow_one]
def reflected (a b r x:ℝ):=(k.restore x-1)*(x-1)*(max r (b*k.liftY (k.restore x) x+1/a))^(mass a b-1)
lemma cref (hr:0<r):Continuous (k.reflected a b r):=by
  have hh:=k.crest
  have h:Continuous (fun x:ℝ=>max r (b*k.liftY (k.restore x) x+1/a)):=by unfold liftY;fun_prop
  exact ((hh.sub continuous_const).mul (continuous_id.sub continuous_const)).mul
    (h.rpow_const (fun _=>.inl (hr.trans_le (le_max_left _ _)).ne'))
lemma reflect_eq (h:0≤k.Y p) (hr:r≤k.edge a b p):k.reflected a b r (k.R p)=k.F p*k.edge a b p^(mass a b-1):=by
  unfold reflected;rw [k.reinstated h,show b*k.liftY (k.Y p) (k.R p)+1/a=k.edge a b p from rfl,max_eq_right hr];rfl
def flux (a b r:ℝ) (p:Plane):=
  k.T*(mass a b-1)*(k.primitive a b p-((1+mass a b)*k.T/k.A)*(∫x in 0..k.R p,k.reflected a b r x))
lemma cflux (ha:0<a) (hb:b<0) (hr:0<r):Continuous (k.flux a b r):=by
  have hc:Continuous (fun x=>∫s in 0..x,k.reflected a b r s):=continuous_iff_continuousAt.mpr
    fun x=>((k.cref hr).integral_hasStrictDerivAt 0 x).hasDerivAt.continuousAt
  exact continuous_const.mul ((k.cprim ha hb).sub (continuous_const.mul (hc.comp k.cR)))
def derivative (a b:ℝ) (p:Plane):=(1+mass a b)*k.T^2*k.F p*((mass a b-1)*k.V p*
  (k.edge a b p^(mass a b-1)-(-k.gap a b p)^(mass a b-1)))
include hl hz in
theorem rate_flux (h:k.Roots a b) (ha:0<a) (hb:b<0) (hr:0<r) (t:ℝ) (he:r≤k.edge a b (z t)):
    HasDerivAt (k.flux a b r ∘ z) (u t*k.derivative a b (z t)) t:=by
  have h₁:=k.advance hz hl h ha hb t
  have h₂:=(((k.cref (a:=a) (b:=b) hr).integral_hasStrictDerivAt 0 (k.R (z t))).hasDerivAt.comp t (k.factorY hz hl t))
  refine ((h₁.fun_sub (h₂.const_mul ((1+mass a b)*k.T/k.A))).const_mul (k.T*(mass a b-1))).congr_deriv ?_
  unfold derivative;rw [k.reflect_eq (k.upper hl _ (hz.path _)) he]
  field_simp [k.low.ne];ring
end Chart
end Chambers.Portico
