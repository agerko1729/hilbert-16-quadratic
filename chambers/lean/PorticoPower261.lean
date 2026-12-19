import PorticoLine261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Chart
variable (k:Chart f K) {z:ℝ→Plane} {u:ℝ→ℝ} (hz:History f K z u) (hl:Carrier f K)
variable {a b r:ℝ}
def radiate (x:ℝ):=x^(-k.A)
def R:=k.radiate ∘ k.Y
def V (p:Plane):=k.X p*k.R p
def liftY (x r:ℝ):=(x*r-1)/(1-k.A)+(r-1)/k.A
def J (p:Plane):=k.liftY (k.Y p) (k.R p)
def T:= -1-k.C/k.A
def S:= (1-k.A)*k.C
def F (p:Plane):=(k.Y p-1)*(k.R p-1)
lemma bank:0<1-k.A:=sub_pos.mpr (k.low.trans zero_lt_one)
lemma pos:0<k.S:=mul_pos k.bank k.high
lemma activeT:k.T≠0:=by
  intro he;unfold T at he;field_simp [k.low.ne] at he
  apply k.active;linarith only [he]
lemma cr:Continuous k.radiate:=Real.continuous_rpow_const (neg_pos.mpr k.low).le
lemma cR:Continuous k.R:=k.cr.comp k.cy
lemma cV:Continuous k.V:=k.cx.mul k.cR
lemma cJ:Continuous k.J:=((k.cy.mul k.cR).sub continuous_const |>.div_const _).add ((k.cR.sub continuous_const).div_const _)
lemma cF:Continuous k.F:=(k.cy.sub continuous_const).mul (k.cR.sub continuous_const)
lemma at_one (he:k.Y p=1):k.R p=1 ∧ k.J p=0 ∧ k.V p=k.X p:=by simp [R,V,J,liftY,radiate,he]
lemma fpos (he:0≤k.Y p) (hn:k.Y p≠1):0<k.F p:=by
  have hi:=neg_pos.mpr k.low
  unfold F R radiate
  rcases lt_or_gt_of_ne hn with hs|hs
  · have hh:=Real.rpow_lt_rpow he hs hi;rw [Real.one_rpow] at hh
    exact mul_pos_of_neg_of_neg (sub_neg.mpr hs) (sub_neg.mpr hh)
  have hh:=Real.rpow_lt_rpow zero_le_one hs hi;rw [Real.one_rpow] at hh
  exact mul_pos (sub_pos.mpr hs) (sub_pos.mpr hh)
lemma fnon (he:0≤k.Y p):0≤k.F p:=(eq_or_ne (k.Y p) 1).elim (fun h=>by simp [F,h]) (fun h=>(k.fpos he h).le)
include hz hl
lemma factorY (t:ℝ):HasDerivAt (k.R ∘ z) (-k.A*u t*k.V (z t)) t:=by
  rcases (k.upper hl _ (hz.path t)).eq_or_lt with he|he
  · have ht:=k.axis hz he.symm
    have hm:(k.R ∘ z)=fun _=>0:=by funext y;simp [R,radiate,ht,Real.zero_rpow (neg_ne_zero.mpr k.low.ne)]
    rw [hm,V,show k.R (z t)=0 from congrFun hm t,mul_zero,mul_zero]
    exact hasDerivAt_const ..
  have ht:=k.rateY _ _ hz t
  have hR:HasDerivAt k.radiate ((-k.A)*(k.Y (z t))^(-k.A-1)) (k.Y (z t)):=Real.hasDerivAt_rpow_const (.inl he.ne')
  apply (hR.comp t ht).congr_deriv
  unfold V R radiate
  rw [Real.rpow_sub_one he.ne']
  simp only [comp_apply];field_simp
lemma jrate (t:ℝ):HasDerivAt (k.J ∘ z) (u t*(k.Y (z t)-1)*k.V (z t)) t:=by
  have hr:=k.factorY hz hl t
  apply (((((k.rateY _ _ hz t).fun_mul hr).sub_const 1).div_const (1-k.A)).fun_add ((hr.sub_const 1).div_const k.A)).congr_deriv
  unfold V;simp only [comp_apply]
  field_simp [k.bank.ne',k.low.ne];ring
lemma vrate (t:ℝ):HasDerivAt (k.V ∘ z) (u t*((k.Y (z t)-1)*(k.B*k.V (z t)+k.S*k.J (z t)-1)+k.T*k.F (z t))) t:=by
  apply ((k.rateX _ _ hz t).fun_mul (k.factorY hz hl t)).congr_deriv
  unfold V J liftY S T F;simp only [comp_apply]
  field_simp [k.bank.ne',k.low.ne];ring
end Chart
end Chambers.Portico
