import PorticoPike261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Hill
open Data (heat score a b c d model pose Tower H P R)
variable {A B W s r l:ℝ} {u z:Data}
open Data (span one two)
def speedW (v:Data):=b v/2-d v
lemma gain (h:Tower u):score (aim u s l)=a u*(heat u*(5*heat u+1)+s*X u)+l*span (hot u):=by
  have he:=ceq h
  simp [score,aim,row,vector,two,one,span,motion,X,factor,gamma,a,b,c,d] at he ⊢
  linear_combination -2*s*he
lemma flat_wind (h:Tower u):score (wind u)=0:=by rw [wind,gain h,mueq];ring
lemma ebb (h:Tower u):speedW (two u (right u) (hot u))≤1+zone u+2*size u*offset u:=by
  let r:=right u
  let t:=hot u
  let D:=size u
  have he:speedW (two u r t)=1+zone u-4*b u-2*a u*(r*t+3)*(r+t):=by
    rw [zone,Data.heat_eq];simp [speedW,two,a,b,c,d];ring
  obtain ⟨ha,hb⟩:=eqs h
  have hi:b u*radius u=D*(1-r^2):=by rw [hb,mul_assoc,coeq]
  have hv:(1+zone u+2*D*offset u-speedW (two u r t))*radius u=2*D*(offset u)^2:=by
    rw [he];unfold radius offset D r t at *
    linear_combination 4*hi+2*(right u*hot u+3)*(right u+hot u)*ha
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (rad (u:=u))
  rw [hv];have:=total h;positivity
lemma cooling (h:Tower u):2*speedW (wind u)≤ -(heat u)^2*run u:=by
  have he:2*speedW (wind u)=heat u*run u+2*Mu u*speedW (two u (right u) (hot u)):=by
    simp [wind,aim,vector,row,motion,run,speedW,a,b,d];ring
  have hi:2*speedW (wind u)*X u=
      heat u*run u*X u-heat u*((5*zone u-3)*speedW (two u (right u) (hot u))):=by
    rw [he,zone]
    linear_combination 2*speedW (two u (right u) (hot u))*(mueq (u:=u))
  have hh:=(mul_le_mul_of_nonneg_left (ebb h) (bounds h).2.2).trans (ceiling h)
  apply le_of_mul_le_mul_right _ (xp (u:=u))
  rw [hi];linarith only [mul_le_mul_of_nonpos_left hh h.high.le]
lemma charge : |x*y*(x+y)|≤factor x y ∧ |x^2+y^2+4*x*y+2|≤factor x y:=by
  have h:=factor_lb (x:=x) (y:=y)
  constructor
  · rw [abs_le];constructor
    · nlinarith only [h,sq_nonneg (x+x*y),sq_nonneg (y+x*y),sq_nonneg x,sq_nonneg y]
    nlinarith only [h,sq_nonneg (x-x*y),sq_nonneg (y-x*y),sq_nonneg x,sq_nonneg y]
  rw [abs_le,factor];constructor
  · nlinarith only [sq_nonneg (x+y),sq_nonneg (x*y+1),sq_nonneg (x*y)]
  nlinarith only [sq_nonneg (x*y)]
def climb (u:Data):= -heat u*(3*b u-2*zone u)+Mu u*((right u)^2+(hot u)^2+4*right u*hot u+2)
lemma rising (h:Tower u):a (wind u)=a u*climb u:=by
  have he:=ceq h
  simp [wind,aim,vector,row,motion,alpha,climb,zone,two,a,b,c,d] at he ⊢
  linear_combination -Mu u*he
lemma reach (h:Local.Quill u):|climb u|≤10*((size u)^2+1) ∧ |b (wind u)|≤10*((size u)^2+1):=by
  have hm:=mup h
  have ht: |heat u|≤1:=by rw [abs_of_neg h.1.high];linarith only [h.1.low]
  have hz: |zone u|≤1:=by rw [abs_of_pos (bounds h.1).1];exact (zone_bounds h.1).2.le
  have hb: |b u|≤(size u)^2+1:=by
    rw [area,abs_le];constructor <;>nlinarith only [sq_nonneg (b u-1),sq_nonneg (b u+1),sq_nonneg (a u)]
  obtain ⟨hq,hr⟩:=charge (x:=right u) (y:=hot u)
  have hh (v:ℝ) (hv:|v|≤X u):|Mu u*v|≤1:=by
    rw [abs_mul,abs_of_pos hm];exact (mul_le_mul_of_nonneg_left hv hm.le).trans (mus h.1)
  constructor
  · unfold climb
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_neg]
    have hv:=mul_le_mul_of_nonneg_right ht (abs_nonneg (3*b u-2*zone u))
    have hi:=abs_sub (3*b u) (2*zone u)
    rw [abs_mul,abs_mul] at hi;norm_num at hi
    linarith only [hi,hv,hh _ hr,hz,hb,sq_nonneg (size u)]
  have he:b (wind u)=12*(a u)^2*heat u-4*a u*(Mu u*(right u*hot u*(right u+hot u))):=by
    simp [wind,aim,vector,row,motion,beta,two,a,b,c,d];ring
  rw [he]
  refine (abs_sub ..).trans ?_
  have hi:=mul_le_mul_of_nonneg_left ht (by positivity:0≤12*(a u)^2)
  have hj:=mul_le_mul_of_nonneg_left (hh _ hq) (show 0≤4*a u by have:=h.1.up;positivity)
  rw [abs_mul,abs_of_nonneg (by positivity:0≤12*(a u)^2),abs_mul,abs_of_pos (mul_pos (by norm_num: (0:ℝ)<4) h.1.up),area]
  nlinarith only [hi,hj,sq_nonneg (b u),sq_nonneg (a u-1)]
end Hill
end Chambers.Portico
