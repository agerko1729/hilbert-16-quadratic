import HingePierMeter261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Affine
open Ore.Gust (Vec raw power)
namespace Pier
variable {f g:Coeff} {m z w u v:Plane} {M N:Matrix2} {p q:Vec} {s t:ℝ}
open FourCycles (Params)
open Ascend.Basin (Mark Area)
open Bautin (model)
open Ascend (vertex omega)
variable {b:Params}
open FourCycles.Oblique (NegativeFrame)
open Trident (Cx Cy)
variable (h:Mark b) (a:NegativeFrame b)

include h a
theorem fast (hq:b.q<0):0<b.k*a.r-(1+b.q)*b.t:=by
  have hy:0<b.k*a.r-b.q*b.t:=sub_pos.mpr ((mul_neg_of_neg_of_pos hq h.t_pos).trans (mul_pos h.k_pos a.positive))
  have hh:b.k*b.θ=(b.k*a.r-b.q*b.t)*(b.k*a.r-(1+b.q)*b.t):=by
    unfold Params.θ Params.t
    have hk:=h.k_pos.ne'
    have ht:=h.bank.ne'
    rw [←a.root]
    generalize hu:1+2*b.q=w at ht ⊢
    field_simp;rw [←hu];ring
  exact pos_of_mul_pos_right (hh ▸ mul_pos h.k_pos h.theta) hy.le
theorem force_eq:(omega b)^3*Hopf.first (model b) (vertex b)+(b.k-b.q*b.A)*(omega b)^2=
    (1+b.A)*(a.r*b.A-b.t)*(b.k*b.t+(b.k*a.r-1)*b.A):=by
  rw [show omega b ^ 3=omega b ^ 2*omega b by ring,mul_assoc,h.value]
  unfold Ascend.ratio₀
  have ht:=h.freq_pos.ne'
  rw [←a.root]
  field_simp;unfold Params.k;ring
theorem forward (hq:b.q<0):0<a.r*b.A-b.t:=by
  have hx:0<b.k-b.q*b.A:=sub_pos.mpr ((mul_neg_of_neg_of_pos hq h.pos).trans h.k_pos)
  have hh:=add_pos_of_nonneg_of_pos (mul_nonneg (pow_pos h.freq_pos 3).le h.nonneg) (mul_pos hx (sq_pos_of_pos h.freq_pos))
  rw [force_eq h a] at hh
  have hc:=Trident.kfast a (h.toArea.negative_C hq)
  exact pos_of_mul_pos_right (pos_of_mul_pos_left hh (add_pos (mul_pos h.k_pos h.t_pos)
    (mul_pos (sub_pos.mpr hc) h.pos)).le) (add_pos zero_lt_one h.pos).le
theorem reach_eq:(-FourCycles.Oblique.c b a.r)*b.A*Cy a b.A=(a.r*b.A-b.t)^2+(omega b)^2:=by
  rw [h.sq,Cy,FourCycles.Oblique.f]
  have hu:=h.pos.ne'
  have hv:=a.det.ne
  field_simp
  rw [←a.root]
  unfold FourCycles.Oblique.c Params.k
  linear_combination b.A*a.r*(Ascend.id_t h.range)
theorem axis_eq:Cx a b.A=a.r*b.A-b.t+b.q*Cy a b.A:=by
  unfold Cx Cy Params.k
  have hu:=h.pos.ne'
  field_simp
  linear_combination Ascend.id_t h.range
theorem crossed:(-FourCycles.Oblique.c b a.r)*b.A*(b.k-b.q*b.A)*Cx a b.A=
    (a.r*b.A-b.t)*b.A*(b.k*a.r-(1+b.q)*b.t)-b.q*((omega b)^3*Hopf.first (model b) (vertex b)):=by
  rw [axis_eq h a]
  have he:=force_eq h a
  have hf:=reach_eq h a
  unfold FourCycles.Oblique.c Params.k at *
  linear_combination b.q*(1-b.q-b.q*b.A)*hf+b.q*he+(a.r*b.A-b.t)*b.A*(Ascend.id_t h.range)
theorem tilt_pos (hq:b.q<0):0<Cx a b.A ∧ 0<Cy a b.A:=by
  have hi:=mul_pos (neg_pos.mpr a.det) h.pos
  have hu:0<b.k-b.q*b.A:=sub_pos.mpr ((mul_neg_of_neg_of_pos hq h.pos).trans h.k_pos)
  have he:=mul_pos (mul_pos (forward h a hq) h.pos) (fast h a hq)
  have hj:=mul_nonpos_of_nonpos_of_nonneg hq.le (mul_nonneg (pow_pos h.freq_pos 3).le h.nonneg)
  exact ⟨pos_of_mul_pos_right ((crossed h a).symm ▸ sub_pos.mpr (hj.trans_lt he)) (mul_pos hi hu).le,
    pos_of_mul_pos_right ((reach_eq h a).symm ▸ add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos h.freq_pos)) hi.le⟩

end Pier

end Chambers.Hinge
