import SkiesHollyRoots261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Deck
open Chambers.Affine Trine
open Offset (Raw)
open FourCycles (Params)
open Chart Wheel
open Holly (Span)
variable (v:Deck) {p:Params} {x y:ℝ}

theorem vane_dec (h:Span p) (hx:x<y) (hy:y<0):v.X p y<v.X p x:=by
  have ht:0<p.t:=by have :=h.q;unfold Params.t;positivity
  have hv: -p.A*p.t/x< -p.A*p.t/y:=by
    apply lt_of_mul_lt_mul_right _ (mul_pos_of_neg_of_neg (hx.trans hy) hy).le
    rw [←mul_assoc,div_mul_cancel₀ _ (hx.trans hy).ne,mul_comm x y,←mul_assoc,div_mul_cancel₀ _ hy.ne]
    exact mul_lt_mul_of_neg_left hx (mul_neg_of_neg_of_pos (neg_neg_of_pos h.pos) ht)
  rw [v.view_X,v.view_X]
  linarith only [mul_lt_mul_of_pos_left hx (mul_pos (sub_pos.mpr v.narrow) v.hs),
    mul_lt_mul_of_neg_left hv (mul_neg_of_pos_of_neg v.tilt v.clock)]
theorem vane_center (hf:v.fit p) (h:Span p) (hb:v.left<0) (hx:x∈Ioo (-1:ℝ) 0):v.X p x<v.X p p.A:=by
  have hp:0<1+2*p.q:=by linarith only [h.q]
  have ha:0< -v.q*v.B*p.t-(1-v.K*v.q):=by
    rw [sub_pos,Params.t,←div_eq_mul_inv,lt_div_iff₀ hp,←hf.1]
    unfold left B at *;linarith only [hb]
  have hu:0<(1-v.K*v.q)*x-v.q*v.B*p.t:=by
    linarith only [ha,mul_lt_mul_of_pos_left hx.1 (sub_pos.mpr v.narrow)]
  have he:(v.X p p.A-v.X p x)*(-x)=v.s*(p.A-x)*((1-v.K*v.q)*x-v.q*v.B*p.t):=by
    rw [v.view_X,v.view_X]
    unfold T;field_simp [h.pos.ne',hx.2.ne];ring
  exact sub_pos.mp (pos_of_mul_pos_left (he.symm ▸ mul_pos (mul_pos v.hs (sub_pos.mpr (hx.2.trans h.pos))) hu) (neg_nonneg.mpr hx.2.le))

theorem vane_high (hf:v.fit p) (h:Span p) (hb:v.left<0) (hx:x∈Ioo (-1:ℝ) 0) (hy:0<y) (ha:y≤p.A):v.X p x<v.X p y:=by
  apply (v.vane_center hf h hb hx).trans_le
  have hv: -p.A*p.t/y≤ -p.A*p.t/p.A:=(div_le_div_iff₀ hy h.pos).mpr
    (mul_le_mul_of_nonpos_left ha (mul_neg_of_neg_of_pos (neg_neg_of_pos h.pos) h.t_pos).le)
  rw [v.view_X,v.view_X]
  linarith only [mul_le_mul_of_nonneg_left ha (mul_pos (sub_pos.mpr v.narrow) v.hs).le,
    mul_le_mul_of_nonpos_left hv (mul_neg_of_pos_of_neg v.tilt v.clock).le]
theorem vane_pressure (p:Params) (m:Plane):
    m.2*v.L p*(v.map p m).2=(m.1+v.z p*m.2)^2+det (v.rf p) m-(m.1+v.z p*m.2)*tr (v.rf p) m:=by
  rw [rf,Pole.Shore.raw_trace,v.view]
  simp [det,Offset.Raw.make,invert,A,left,j,z];ring
theorem vane_neg (hl:0<v.L p) (m:Plane) (he:vel (v.rf p) m=0) (ht:tr (v.rf p) m^2≤4*det (v.rf p) m)
    (hh:0<(v.map p m).2):m.1<0:=by
  have hu:0≤m.2*v.L p*(v.map p m).2:=by
    rw [v.vane_pressure]
    linarith only [ht,sq_nonneg (2*(m.1+v.z p*m.2)-tr (v.rf p) m)]
  rw [mul_assoc] at hu
  have hv:=nonneg_of_mul_nonneg_left hu (mul_pos hl hh)
  rw [rf,v.old] at he
  have hj:m.1*m.2+1=0:=congrArg Prod.snd he
  exact neg_of_mul_neg_left (by linarith only [hj]) hv
end Chambers.Skies.Median.Haven.Deck