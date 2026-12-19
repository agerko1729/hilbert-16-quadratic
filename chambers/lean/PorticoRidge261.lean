import PorticoPorch261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Ridge
open Data (P H R model score)
variable {u v A B k l:ℝ}
def box (u v A B:ℝ):Data:= ((-A*u*v,1+2*B),(A*(1-2*u*v)+B*(v-u),A*(u-v)+u*v*B-1-2*B))
def left (u v A B:ℝ):=1+2*B+A*v-u*(box u v A B).c
def right (u v A B:ℝ):= -1-2*B+A*u-v*(box u v A B).c
def hi (u v A B:ℝ):=4*(box u v A B).a^2+2*(box u v A B).b*(box u v A B).d
lemma add_eq:left u v A B+right u v A B=(u+v)*(A-(box u v A B).c):=by unfold left right;ring
lemma cubic:H (box u v A B) x=(1+u*x)*(1-v*x)*(A*x-B):=by
  unfold H R P box Data.a Data.b Data.c Data.d;ring
lemma testing (hg:0<hi u v A B) (hl:0<left u v A B) (hr:0<right u v A B) (hA:0<A) (hB:B=A*t) (hp:0<P (box u v A B) t):
    Data.Open (box u v A B):=by
  let w:=box u v A B
  let Y:=w.b*(w.b-1)-4*w.a*w.c
  let Z:=2*w.c*w.d-w.a*(1-w.b)
  let X:=hi u v A B
  have he:X*Y-Z^2=4*A*left u v A B*right u v A B*P w t:=by
    unfold X Y Z w hi left right P box Data.a Data.b Data.c Data.d;rw [hB];ring
  have hk:0<X*Y-Z^2:=he.symm ▸ mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hA) hl) hr) hp
  apply Data.testing.mpr
  intro p hn
  change 0<X*p.1^2+2*Z*p.1*p.2+Y*p.2^2
  by_cases hh:p.2=0
  · have hf:p.1≠0:=fun he=>hn (Prod.ext he hh)
    rw [hh];linarith only [mul_pos (show 0<X from hg) (sq_pos_of_ne_zero hf)]
  apply pos_of_mul_pos_right _ (show 0≤X from hg.le)
  linarith only [mul_pos hk (sq_pos_of_ne_zero hh),sq_nonneg (X*p.1+Z*p.2)]
def speed (u v t:ℝ):=(2-t^2)*(u-v)-3*t*(1+u*v)
def price (u v A B:ℝ):Data:=((A*(u^2+v^2-4*u*v+(u*v)^2)+(box u v A B).c*u*v,4*A*(u-v)),
  (3*A+u*v*(box u v A B).c,-u*v*(3*(box u v A B).b+2*(box u v A B).d-1-6*A*(u-v))))
def rise (u v A B t:ℝ):=P (price u v A B) t+(2*(box u v A B).a*t+(box u v A B).b)*speed u v t
lemma score_pos (hu:0≤u) (hv:0≤v) (ha:0<A) (hc:0≤(box u v A B).c):0<score (price u v A B):=by
  have he:score (price u v A B)=A*((u-v)^2+(u*v-1)^2+2)+2*u*v*(box u v A B).c:=by unfold score price Data.a Data.c;ring
  rw [he];positivity
lemma slope (hu:0≤u) (hv:0≤v) (ha:0<A) (hc:0<(box u v A B).c) (he:B=A*t)
    (hj:0<1+t*u) (hf:0<1-t*v) (hl:0<left u v A B) (hr:0<right u v A B)
    (hp:P (box u v A B) t=0): t<0 ∧ u*v<1 ∧ (box u v A B).c< -t*u*A:=by
  have hk:left u v A B*t=A*(1+t*u)*(t*u+2*u*v-1):=by
    unfold left box Data.c;unfold P box Data.a Data.b Data.c at hp;rw [he] at hp ⊢;linear_combination hp
  have hh:right u v A B*t=A*(1-t*v)*(t*v-2*u*v+1):=by
    unfold right box Data.c;unfold P box Data.a Data.b Data.c at hp;rw [he] at hp ⊢;linear_combination -hp
  have h₁: t+A*(2-u*v)*t^2+(box u v A B).c=0:=by
    unfold P at hp;change -A*u*v*t^2+(1+2*B)*t+_=0 at hp
    linear_combination hp-2*t*he
  have h₂:t<0:=by
    by_contra! hn
    have hw:0≤t*v-2*u*v+1:=nonneg_of_mul_nonneg_right (hh ▸ mul_nonneg hr.le hn) (mul_pos ha hf)
    have h₃:0≤2-u*v:=by linarith only [hw,hf]
    linarith only [hc,h₁,hn,mul_nonneg (mul_nonneg ha.le h₃) (sq_nonneg t)]
  have hx:=neg_of_mul_neg_right (hk ▸ mul_neg_of_pos_of_neg hl h₂) (mul_pos ha hj).le
  have hy:=neg_of_mul_neg_right (hh ▸ mul_neg_of_pos_of_neg hr h₂) (mul_pos ha hf).le
  refine ⟨h₂,by linarith only [hx,hj],?_⟩
  change A*(1-2*u*v)+B*(v-u)<_
  rw [he];linarith only [mul_neg_of_pos_of_neg ha hy]
theorem rising (hu:0≤u) (hv:0≤v) (ha:0<A) (hc:0<(box u v A B).c) (he:B=A*t)
    (hj:0<1+t*u) (hf:0<1-t*v) (hl:0<left u v A B) (hr:0<right u v A B)
    (hp:P (box u v A B) t=0):0<rise u v A B t:=by
  obtain ⟨ht,hw,hd⟩:=slope hu hv ha hc he hj hf hl hr hp
  have h₁:t+A*(2-u*v)*t^2+(box u v A B).c=0:=by
    unfold P at hp;change -A*u*v*t^2+(1+2*B)*t+_=0 at hp
    linear_combination hp-2*t*he
  have h₂:1<A*(u-2*t):=by
    by_contra! hb
    have hh:=mul_le_mul_of_nonneg_left hb (neg_nonneg.mpr ht.le)
    linarith only [h₁,hd,hh,show 0≤A*u*v*t^2 by positivity]
  have h₃:v<A*(1-v*t)^2:=by
    have hh:0<(1-v*t)^2-v*(u-2*t):=by linarith only [hw,sq_nonneg (v*t)]
    linarith only [mul_pos ha hh,mul_le_mul_of_nonneg_left h₂.le hv]
  have eqn:(1+t^2)*rise u v A B t=(2-t^2)*(u-v)-t*(t^2*u*v+4*u*v+3)+3*A*(1+t*u)^2*(1-t*v)^2:=by
    unfold rise speed price P box Data.a Data.b Data.c Data.d
    unfold P box Data.a Data.b Data.c at hp
    rw [he] at hp ⊢
    linear_combination (-t^3*u+t^3*v-2*t^2*u*v-3*t^2+2*t*u-2*t*v+u*v)*hp
  apply pos_of_mul_pos_right _ (show 0≤1+t^2 by positivity)
  rw [eqn]
  linarith only [mul_le_mul_of_nonneg_right h₃.le (sq_nonneg (1+t*u)),mul_pos (neg_pos.mpr ht) hj,ht,hu,
    mul_nonneg hv (sq_nonneg (1+t*u)),mul_nonneg hv (sq_nonneg (t*u)),mul_nonneg hv (sq_nonneg t),
    mul_nonneg (neg_nonneg.mpr ht.le) (show 0≤t^2*u*v by positivity)]
end Ridge
end Chambers.Portico
