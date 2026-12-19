import SkiesCoastBelow261
import AscendFullBox261
open Set
noncomputable section
namespace Chambers.Skies.Median
open Chambers.Affine Trine Wheel Chart
variable {w:Data}
namespace Pole
variable (p:Pole w)
def near:ℝ:=if p.σ=1 then w.A else -w.v
def far:ℝ:=if p.σ=1 then -w.v else w.A
structure Shore:Prop where
  h:w.Roots
  ht:Turns w
  side:p.σ=1 ∧ 0<(hi w).δ ∨ p.σ= -1 ∧ (lo w).δ<0
namespace Shore
variable {p} (h:p.Shore)
include h
theorem order:p.σ*p.g<0 ∧ p.Y p.far<p.Y w.B ∧ p.Y w.B<p.Y p.near ∧ p.Y p.near<0 ∧ 0<p.Y w.C:=by
  rcases h.side with ⟨hs,hd⟩|⟨hs,hd⟩
  · simpa only [far,near,hs,ite_true,one_mul] using p.above_order h.h h.ht hs hd
  have he:p.σ≠1:=by rw [hs];norm_num
  simp only [far,near,ite_eq_right he]
  rw [hs,neg_one_mul,neg_lt_zero]
  exact p.below_order h.h h.ht hs hd
theorem axis:0<p.raw.N:=by
  have ha:=mul_pos_of_neg_of_neg (p.signB h.h) h.order.1
  have he:0<p.raw.B*p.raw.g:=by
    change 0<p.raw.B*p.g
    rw [show p.σ*p.raw.B*(p.σ*p.g)=p.σ^2*(p.raw.B*p.g) by ring,p.σsq,one_mul] at ha
    exact ha
  change 0<p.raw.B*(1+2*p.tilt)*p.raw.g
  rw [mul_right_comm]
  exact mul_pos he (by linarith only [p.tpos h.h])
def ray:p.c.Roots:=Classical.choice (Tests.roots h.axis)
def par:=h.ray.params
def val (x:Plane):=h.ray.change.map (p.map x)
def T:=p.raw.B*h.ray.s
theorem clock:p.σ*h.T<0:=by
  rw [T,←mul_assoc];exact mul_neg_of_neg_of_pos (p.signB h.h) h.ray.hs
theorem incl:0<h.par.q:=p.tpos h.h
theorem smaller:h.par.q<1:=p.small h.h
theorem head:0<h.par.A:=div_pos h.ray.hr h.ray.hs
theorem regular:h.par.saddleRange:=h.par.saddleRange_of_positive h.head h.incl h.smaller
theorem Cneg:h.par.C<0:=div_neg_of_neg_of_pos (p.signC h.h) (sq_pos_of_ne_zero h.ray.B_ne)
theorem contrast:0<1+4*h.par.k*h.par.C:=by
  have hb:p.raw.B≠0:=h.ray.B_ne
  have hi:p.raw.B^2+4*(1-p.tilt)*p.raw.C=(w.k-1)^2:=by
    simp only [raw,mul_pow,p.σsq,one_mul];ring
  change 0<1+4*(1-p.tilt)*(p.raw.C/p.raw.B^2)
  rw [show 1+4*(1-p.tilt)*(p.raw.C/p.raw.B^2)=(p.raw.B^2+4*(1-p.tilt)*p.raw.C)/p.raw.B^2 by field_simp,hi]
  exact div_pos (sq_pos_of_pos (sub_pos.mpr h.h.k)) (sq_pos_of_ne_zero hb)
theorem rate (x:Plane):h.par.field.trace (h.val x)=tr w.f x/h.T:=by
  rw [par,val,h.ray.trace]
  have he:=((p.frame h.h).eigenvalues x).1
  rw [←field_trace,Tests.spec] at he
  exact congrArg (·/h.T) he
theorem zero {x:Plane} (hz:vel w.f x=0):h.par.field.eval (h.val x)=0:=by
  apply h.ray.change.equilibrium
  unfold c;rw [←Tests.spec,field_eval]
  exact (frame_zeros (p.frame h.h) x).mpr hz
theorem height (x:ℝ):(h.val (-x,1/x)).2=p.Y x/h.ray.s:=h.ray.ordinate _
theorem top:0<(h.val w.q).2:=by rw [w.zenith,h.height];exact div_pos h.order.2.2.2.2 h.ray.hs
theorem count:((field w.f).nest w.q).encard = (h.par.field.nest (h.val w.q)).encard:=by
  rw [(p.frame h.h).conjugacy.nest_count w.q]
  change ((field p.raw.make).nest (p.map w.q)).encard=_
  rw [Tests.spec];exact h.ray.change.nest_count _
end Shore
end Pole
end Chambers.Skies.Median