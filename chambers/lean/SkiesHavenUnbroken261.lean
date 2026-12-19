import SkiesHavenInitial261
import SkiesMiddleArea261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven
open Chambers.Affine Trine
open Offset (Raw)
open FourCycles (Params)
namespace Deck
variable (v:Deck) (p:Params)
def largePole:= -v.K/v.B
theorem pole_pos:0<v.largePole:=div_pos_of_neg_of_neg (neg_neg_of_pos (zero_lt_one.trans v.k)) v.negative
theorem pole_high:1<2*(1-v.q)*v.largePole:=by
  apply lt_of_mul_lt_mul_right _ (neg_pos.mpr v.negative).le
  have he:v.largePole*(-v.B)=v.K:=by unfold largePole;field_simp [v.negative.ne]
  rw [mul_assoc,he]
  unfold B
  linarith only [v.k]
theorem pole_exact:(1-v.q)*v.largePole^2=v.largePole+v.C/v.B^2:=by
  unfold largePole
  field_simp [v.negative.ne]
  unfold C B;ring
theorem pole_a:v.J p/v.T=v.B*p.e-v.K*(1-p.A):=by
  apply (div_eq_iff v.clock.ne).mpr
  unfold J raw;ring
theorem pole_c:v.L p/v.T^2=p.j-v.largePole*(p.A/(1+2*v.q))+
    (v.J p/v.T)*(1-p.A+v.q*(v.J p/v.T)):=by
  have hb:v.B≠0:=v.negative.ne
  have hs:v.s≠0:=v.hs.ne'
  unfold L H raw T largePole;dsimp only
  generalize p.A/(1+2*v.q)=g
  field_simp;ring
theorem unbroken (hf:v.fit p) (ha:Ascend.Basin.Area p):v.L p≠0:=by
  intro he
  have hc:p.C<0:=by
    rw [←hf.2];exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (zero_lt_one.trans v.k) (sub_neg.mpr v.narrow)) (sq_pos_of_ne_zero v.negative.ne)
  apply unruled ha (hf.1 ▸ v.tilt) hc (z:=v.largePole) (a:=v.J p/v.T)
  let a:=v.J p/v.T
  let z:=v.largePole
  have hr:(1-p.q)*z^2=z+p.C:=by rw [←hf.1,←hf.2];exact v.pole_exact
  refine ⟨?_,hr,?_⟩
  · change 1<2*(1-p.q)*z;rw [←hf.1];exact v.pole_high
  have hg:=v.pole_c p
  rw [he,zero_div,hf.1] at hg
  change 0=p.j-z*(p.A/(1+2*p.q))+a*(1-p.A+p.q*a) at hg
  have ht:p.e+z*(1-p.A+p.q*a)+(1-(1-p.q)*z)*a=0:=by
    unfold z a
    rw [←hf.1,v.pole_a]
    unfold largePole
    field_simp [v.negative.ne]
    unfold B;ring
  intro x y
  change (vel (Chart.rect _ _ _ _ _ _ _) _).1-z*(vel (Chart.rect _ _ _ _ _ _ _) _).2=
    (x-z*y-a)*(p.q*x+(1-(1-p.q)*z)*y+(1-p.A)+p.q*a)
  rw [Chart.rect_vel]
  dsimp
  linear_combination -y^2*hr + y*ht - hg
end Deck
end Chambers.Skies.Median.Haven