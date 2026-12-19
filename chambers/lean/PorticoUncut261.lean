import PorticoCross261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Rotor
open Data (model)
variable {u:Data} {s:ℝ}
variable (hn:v≠0) (hd:D u v=0) (hl:leadingTag (model u)= -2)
    (hg:Guard (model u) K) (hk:Carrier (model u) K) (hs:Data.score u≠0)
include hn hd hl hg hk hs
set_option maxHeartbeats 500000 in
theorem uncut:H u v≠0:=by
  intro hh
  let e:=E u v
  have ha:=side hn hd hl
  have he:e≠0:=right_ne_zero_of_mul ha.ne
  have hv:=sq_pos hn
  have hj:=coeff (u:=u) (v:=v)
  rw [hd,hh,mul_zero,add_zero,add_zero,zero_mul,sub_zero] at hj
  have ho: (A u v+C u v)*B u v≠0:=hj.trans_ne (mul_ne_zero (pow_ne_zero _ hv.ne') hs)
  let x:=fun p=>e*xx v p
  let y:=fun p=>1+e*yy v p
  let q:=A u v/e
  let b:=B u v/e
  let c:=C u v/e
  have hq:q<0:=div_neg_iff.mpr (mul_neg_iff.mp ha)
  have hc:0<c:=div_pos_iff.mpr (mul_pos_iff.mp (opp hn hh hl))
  have h₁:b≠0:=div_ne_zero (right_ne_zero_of_mul ho) he
  have h₂:c+q≠0:=by unfold q c;rw [←add_div,add_comm];exact div_ne_zero (left_ne_zero_of_mul ho) he
  have h₃:∀p∈K,y p=1→x p≠0:=by
    intro p hp hy hx
    have hy':e*yy v p=0:=by unfold y at hy;linarith
    exact hg.nonzero hp (not_both hn ((mul_eq_zero.mp hx).resolve_left he) ((mul_eq_zero.mp hy').resolve_left he))
  have h₄:∃p∈K,x p<0 ∧ y p=1:=by
    obtain ⟨p,hp,ha,hb⟩:=rayX hn hg (neg_ne_zero.mpr he)
    exact ⟨p,hp,by unfold x;linarith only [ha],by simp [y,hb]⟩
  have h₅:∃p∈K,0<x p ∧ y p=1:=by
    obtain ⟨p,hp,ha,hb⟩:=rayX hn hg he
    exact ⟨p,hp,ha,by simp [y,hb]⟩
  have h₆:∀z w,History (model u) K z w→∀t,HasDerivAt (x ∘ z)
      (w t*(q*(x (z t))^2+(y (z t)-1)*(b*x (z t)+c*(y (z t)-1)-1))) t:=by
    intro z w hz t
    apply ((hor_D (v:=v) (hz.ode t)).const_mul e).congr_deriv
    rw [horizontal hn];unfold x y q b c;field_simp;ring
  have h₇:∀z w,History (model u) K z w→∀t,HasDerivAt (y ∘ z) (w t*x (z t)*y (z t)) t:=by
    intro z w hz t
    apply (((ver_D (v:=v) (hz.ode t)).const_mul e).const_add 1).congr_deriv
    rw [vertical hn,hd,hh];unfold x y e;ring
  let P:Chart (model u) K:=⟨x,y,q,b,c,hq,hc,h₁,h₂,continuous_const.mul cxx,
    continuous_const.add (continuous_const.mul cyy),h₃,h₄,h₅,h₆,h₇⟩
  have hr:Corners.Room (model u) 0:=⟨hl,Data.zero,Data.det0.symm ▸ zero_lt_one⟩
  exact P.impossible hk (Zeros.finite (leading_of_good_infinity hr.inf) hr.simple)
end Rotor
end Chambers.Portico
