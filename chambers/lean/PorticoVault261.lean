import PorticoAim261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Hill
open Data (heat score a b c d model pose Tower H P R)
variable {A B W s r l:ℝ} {u z:Data}
def radius (u:Data):=1+(right u)^2
def cosine (u:Data):=(1-(right u)^2)/radius u
def zone (u:Data):=1+2*heat u
def offset (u:Data):= -right u*hot u-1
def factor (x y:ℝ):=3+x^2+y^2+4*x*y+3*x^2*y^2
def X (u:Data):=factor (right u) (hot u)
def Mu (u:Data):= -(heat u*(5*heat u+1))/X u
def wind (u:Data):=aim u (Mu u) 0
def run (u:Data):=speed (a u) (b u) (heat u)
def gap (u:Data):=size u-zone u*cosine u
lemma rad:0<radius u:=by unfold radius;positivity
lemma zone_bounds (h:Tower u):3/5≤zone u ∧ zone u<1:=by unfold zone;constructor <;>linarith only [h.low,h.high]
lemma area:(size u)^2=4*(a u)^2+(b u)^2:=by unfold size;rw [Real.sq_sqrt (by positivity)];ring
lemma edge (h:Tower u):0<right u:=(side h.up h.flat).1
lemma total (h:Tower u):0<size u:=by have:=h.up;unfold size;positivity
lemma off (h:Tower u):0<offset u:=by
  have he:=hotter h
  rw [left,lt_div_iff₀ (edge h)] at he;unfold offset;linarith only [he]
lemma factor_lb:1+x^2+y^2+x^2*y^2≤factor x y:=by unfold factor;nlinarith only [sq_nonneg (x*y+1)]
lemma xp:0<X u:=lt_of_lt_of_le (show 0<1+(right u)^2+(hot u)^2+(right u)^2*(hot u)^2 by positivity) factor_lb
lemma mueq:Mu u*X u= -(heat u*(5*heat u+1)):=div_mul_cancel₀ _ xp.ne'
lemma mup (h:Local.Quill u):0<Mu u:=by
  have hv:0<5*heat u+1:=by linarith only [h.2]
  exact div_pos (neg_pos.mpr (mul_neg_of_neg_of_pos h.1.high hv)) xp
lemma mus (h:Tower u):Mu u*X u≤1:=by rw [mueq];nlinarith only [sq_nonneg (heat u),h.low]
lemma ceq (h:Tower u):c u= -a u:=by have ht:=h.flat;unfold score at ht;linarith only [ht]
lemma eqs (h:Tower u):a u*radius u=size u*right u ∧ b u=size u*cosine u:=by
  have hj:2*a u*right u=size u-b u:=mul_div_cancel₀ _ (mul_ne_zero two_ne_zero h.up.ne')
  have he:P u (right u)=0:=by rw [(side h.up h.flat).2.2.factor];ring
  rw [P,ceq h] at he
  have ha:a u*radius u=size u*right u:=by unfold radius;linear_combination right u*hj-he
  refine ⟨ha,?_⟩
  rw [cosine,←mul_div_assoc,eq_div_iff rad.ne']
  unfold radius at *;linear_combination (1+(right u)^2)*hj-2*right u*ha
lemma coeq:cosine u*radius u=1-(right u)^2:=div_mul_cancel₀ _ rad.ne'
lemma sine:(1-cosine u)*radius u=2*(right u)^2:=by
  have hi:=coeq (u:=u);unfold radius at *;linear_combination -hi
lemma perp:(1-(cosine u)^2)*(radius u)^2=4*(right u)^2:=by
  unfold cosine radius;field_simp;ring
lemma wall (h:Tower u):2*border u=size u*radius u+zone u*(right u)^2-1:=by
  obtain ⟨ha,hb⟩:=eqs h
  rw [border,R,zone,Data.heat_eq,hb]
  apply mul_left_cancel₀ (rad (u:=u)).ne'
  have hv:=coeq (u:=u);unfold radius at *
  linear_combination 4*right u*ha+size u*(1-(right u)^2)*hv
lemma gp (h:Tower u): -2*heat u<gap u*radius u:=by
  have hv:= (region h.up h.flat h.high).mp h.base
  have hh:gap u*radius u=2*border u-2*heat u:=by
    rw [gap,wall h];unfold zone
    linear_combination -(1+2*heat u)*(coeq (u:=u))
  rw [hh];linarith only [hv]
lemma gap_pos (h:Tower u):0<gap u:=pos_of_mul_pos_left
  (lt_trans (by linarith only [h.high]) (gp h)) rad.le
lemma vs (h:Tower u):run u=3*(size u)^2-4*zone u*size u*cosine u+(zone u)^2:=by
  rw [area,run,speed,zone,(eqs h).2];ring
lemma vg (h:Tower u):run u=gap u*(gap u+2*size u)+(zone u)^2*(1-(cosine u)^2):=by
  rw [vs h,gap];ring
end Hill
end Chambers.Portico
