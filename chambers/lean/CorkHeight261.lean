import CorkBias261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Basin.Load
open FourCycles FourCycles.Saddle
variable {v:Params} {l n:ℝ}
def third (v:Params):Params:={v with q:=1/3}
def coeff (v:Params) (y:ℝ):ℝ:=y^(1/3-v.q)
def scale (v:Params) (y:ℝ):=coeff v v.A*Saddle.F (third v) y-Saddle.F v y
def ratio (l n:ℝ):ℝ:=(l/n)^(2/3:ℝ)
def cap (l:ℝ):=1/2+9*l/4
theorem power (hy:0<y):S v y=coeff v y*S (third v) y:=by
  unfold S coeff Params.k third
  rw [←Real.rpow_add hy]
  congr 1;ring
theorem top (h:Load v):(third v).indefinite:=⟨h.mode.1,h.mode.2.1,by norm_num [third],by norm_num [third]⟩
theorem linear (h:Load v) (hy:0<y):
    HasDerivAt (scale v) ((coeff v y-coeff v v.A)*heightD (third v) y) y:=by
  refine (((F_deriv _ h.top hy).const_mul _).sub (F_deriv _ h.mode hy)).congr_deriv ?_
  unfold heightD
  rw [power (v:=v) hy,show (third v).A=v.A from rfl]
  ring
theorem mono (h:Load v):MonotoneOn (scale v) (Ioi 0):=by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 0) (fun _ hy=>(h.linear hy).continuousAt.continuousWithinAt)
    (fun _ hy=>(h.linear (interior_subset hy)).differentiableAt.differentiableWithinAt)
  intro y hy
  have hp:0<y:=interior_subset hy
  rw [(h.linear hp).deriv]
  have hs:=S_pos (third v) hp
  rcases le_total v.A y with hh|hh
  · have ht:0≤y-(third v).A:=sub_nonneg.mpr hh
    exact mul_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow h.mode.1.le hh (sub_pos.mpr h.low).le)) (by unfold heightD;positivity)
  have ht:y-(third v).A≤0:=sub_nonpos.mpr hh
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow hp.le hh (sub_pos.mpr h.low).le))
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ht (by positivity)) hs.le) (by positivity))
theorem root (hl:0<l) (hn:0<n):ratio l n ^3*n^2=l^2:=by
  unfold ratio
  rw [←Real.rpow_mul_natCast (div_pos hl hn).le]
  norm_num
  field_simp
theorem ratio_eq (hl:0<l) (hn:0<n):S (third v) l = ratio l n*S (third v) n:=by
  unfold S ratio
  rw [show (third v).k=2/3 by norm_num [third,Params.k],Real.div_rpow hl.le hn.le,div_mul_cancel₀ _ (by positivity)]
theorem cap₀ (h:Load v) (hl:0<l) (hu:l≤1/2) (hn:v.A<n) (he:Saddle.F v l=Saddle.F v n):
    l^2≤ratio l n*cap l*v.A:=by
  have hp:=h.mode.1.trans hn
  have hx:=h.mono hl hp (by linarith only [hu,hn,h.size])
  unfold scale coeff at hx
  rw [he,sub_le_sub_iff_right,mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos h.mode.1 _)] at hx
  unfold Saddle.F at hx
  rw [ratio_eq hl hp,mul_right_comm,mul_comm (S _ n),mul_le_mul_iff_left₀ (S_pos _ hp)] at hx
  have hA:=h.mode.1
  have hA' : 0≤v.A-1:=by linarith only [h.size]
  have hq:0<ratio l n:=Real.rpow_pos_of_pos (div_pos hl hp) _
  have ht(y:ℝ)(hy:0<y):Saddle.K (third v) y= -(3/2)*(1+2*(v.A-1)/y+v.A/(2*y^2)):=by
    simp only [Saddle.K,third,Params.k];field_simp;ring
  rw [ht l hl,ht n hp] at hx
  have hh:1≤ratio l n*(1+2*(v.A-1)/l+v.A/(2*l^2)):=by
    linarith only [hx,show 0≤2*(v.A-1)/n by positivity,show 0<v.A/(2*n^2) by positivity]
  have hi:l^2*(1+2*(v.A-1)/l+v.A/(2*l^2))=l^2+2*(v.A-1)*l+v.A/2:=by field_simp
  have hj:l^2+2*(v.A-1)*l+v.A/2≤cap l*v.A:=by
    unfold cap
    linarith only [mul_nonneg (sub_nonneg.mpr hu) hl.le,mul_nonneg (sub_nonneg.mpr h.size) hl.le,hl]
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg l),congrArg (fun t:ℝ=>ratio l n*t) hi,mul_le_mul_of_nonneg_left hj hq.le]
end Basin.Load
end Chambers.Sct.Inlet
