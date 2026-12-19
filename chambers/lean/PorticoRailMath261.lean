import PorticoSteep261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Hill
open Data (heat score a b c d model pose Tower H P R)
variable {A B W s r l:ℝ} {u z:Data}
open Penn (dp dr)
lemma smooth_heat:ContDiff ℝ 1 heat:=by unfold heat Data.signal score a b c d;fun_prop
lemma smooth_right (ha:0<a u):ContDiffAt ℝ 1 right u:=by
  have hp:(b u)^2+4*(a u)^2≠0:=by positivity
  have hn:2*a u≠0:=by positivity
  unfold right size a b at *;fun_prop
lemma smooth_border (ha:0<a u):ContDiffAt ℝ 1 border u:=by
  have he:=smooth_right ha
  unfold border R a b d;fun_prop
lemma r_eq (ha:0<a u) (hs:score u=0):P u (right u)=0:=by rw [(side ha hs).2.2.factor];ring
lemma J (h:Tower u):2*a u*right u+b u=size u:=by
  have hh:2*a u*right u=size u-b u:=mul_div_cancel₀ _ (mul_ne_zero two_ne_zero h.up.ne')
  linarith only [hh]
def rail (u:Data):= -3*heat u*right u*(a u*radius u+zone u*right u)/radius u
def trail (u:Data):=rail u-2*Mu u*(right u)^2
lemma trail_lb (h:Local.Quill u): -2≤trail u:=by
  have hr:=edge h.1;have hq:=(bounds h.1).1;have ha:=h.1.up;have ht:=neg_pos.mpr h.1.high;have hv:=rad (u:=u)
  have hi:0<rail u:=by unfold rail;rw [neg_mul,←mul_neg];positivity
  have hu:(right u)^2≤X u:=by
    change _≤factor _ _
    nlinarith only [factor_lb (x:=right u) (y:=hot u),sq_nonneg (hot u),sq_nonneg (right u*hot u)]
  unfold trail;linarith only [mul_le_mul_of_nonneg_left hu (mup h).le,mus h.1,hi]
lemma track (h:Tower u): (2*a u*right u+b u)*(R (vector u) (right u)-1/2-rail u*R u (right u))=
    (2*d u*right u-2*a u)*P (vector u) (right u):=by
  have ht:=r_eq h.up h.flat
  have hr:=edge h
  rw [P,ceq h] at ht
  have hb:b u=a u*(1-(right u)^2)/right u:=(eq_div_iff hr.ne').mpr (by linarith only [ht])
  have hd:d u=(b u-1)/2-heat u:=by rw [Data.heat_eq];ring
  unfold P R vector motion rail alpha beta gamma speed zone radius
  rw [hd,hb];simp only [a,b,c,d]
  field_simp;ring
lemma progress (h:Tower u) (hz:dp u (wind u) (right u) s=0):
    dr u (wind u) (right u) s=trail u*R u (right u):=by
  have hr:=r_eq h.up h.flat
  have hv:=Penn.dp_two (u:=u) (s:=Mu u) (x:=right u) (y:=hot u)
  have he:=Penn.dr_two (u:=u) (s:=Mu u) (x:=right u) (y:=hot u)
  rw [hr] at hv he
  have ha:P (wind u) (right u)=P (vector u) (right u)+P (Mu u • Data.two u (right u) (hot u)) (right u):=by
    simp [wind,aim,row,P,a,b,c];ring
  have hb:R (wind u) (right u)=R (vector u) (right u)+R (Mu u • Data.two u (right u) (hot u)) (right u)-1/2:=by
    simp [wind,aim,row,R,a,b,d];ring
  rw [dp,ha] at hz
  rw [dp] at hv
  rw [dr] at he
  rw [dr,hb,trail]
  apply mul_left_cancel₀ ((J h).trans_ne (total h).ne')
  linear_combination track h+(2*d u*right u-2*a u)*(hz-hv)+(2*a u*right u+b u)*he
lemma D_border (h:Tower u):HasDerivAt (fun t:ℝ=>border (u+t • wind u)) (trail u*border u) 0:=by
  let G:=fun t:ℝ=>u+t • wind u
  have he:G 0=u:=by simp [G]
  have hg:HasDerivAt G (wind u) 0:=by
    have hi:=((hasDerivAt_id' (0:ℝ)).smul_const (wind u)).const_add u
    rw [one_smul] at hi;exact hi
  obtain ⟨ha,hb⟩:=Penn.curve hg (((smooth_right h.up).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 hg he.symm)
  simp only [comp_apply,he] at ha hb
  have hh:(fun s=>P (G s) (right (G s)))=ᶠ[𝓝 0] fun _=>0:=by
    have hp:ContinuousAt (fun s=>a (G s)) 0:=hg.continuousAt.fst.fst
    filter_upwards [hp.eventually_const_lt (show 0<a (G 0) by rw [he];exact h.up)] with t ht
    apply r_eq ht
    change score (Data.slide u (wind u) t)=0
    have hv:=flat_wind h
    have hz:=h.flat
    simp [score,Data.slide,a,c] at hv hz ⊢
    linear_combination t*hv+hz
  have ht:=ha.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq hh)
  rw [progress h ht] at hb
  exact hb.neg.congr_deriv (by unfold border;ring)
end Hill
end Chambers.Portico
