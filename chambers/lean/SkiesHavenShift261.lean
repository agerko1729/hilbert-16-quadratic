import SkiesHavenInflate261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven
open Chambers.Affine Trine
open Offset (Raw)
open FourCycles (Params)
namespace Deck
variable (v:Deck) (p:Params)
open Chart
def edge (x:ℝ):=v.rise p (root p x)
def X (x:ℝ):=(v.edge p x).1
theorem view_X (x:ℝ):v.X p x=v.H p-v.s*x+v.q*(v.T*(-p.A*p.t/x)+v.K*v.s*x-v.J p):=by
  unfold X edge rise root back inflate
  rw [Params.xNull_eq]
  dsimp only
  unfold Params.t;ring
variable {p} {x y:ℝ}
theorem dec_X (h:Quay p) (hx:x<y) (hy:y<0):v.X p y<v.X p x:=by
  have ht:0<p.t:=by have :=h.q;unfold Params.t;positivity
  have hv: -p.A*p.t/x< -p.A*p.t/y:=by
    apply lt_of_mul_lt_mul_right _ (mul_pos_of_neg_of_neg (hx.trans hy) hy).le
    rw [←mul_assoc,div_mul_cancel₀ _ (hx.trans hy).ne,mul_comm x y,←mul_assoc,div_mul_cancel₀ _ hy.ne]
    exact mul_lt_mul_of_neg_left hx (mul_neg_of_neg_of_pos (neg_neg_of_pos h.A) ht)
  rw [v.view_X,v.view_X]
  linarith only [mul_lt_mul_of_pos_left hx (mul_pos (sub_pos.mpr v.narrow) v.hs),
    mul_lt_mul_of_neg_left hv (mul_neg_of_pos_of_neg v.tilt v.clock)]
theorem center_high (hf:v.fit p) (h:Quay p) (hb:v.left<0) (hx:x∈Ioo (-1:ℝ) 0):v.X p x<v.X p p.A:=by
  have hp:0<1+2*p.q:=by linarith only [h.q]
  have ha:0< -v.q*v.B*p.t-(1-v.K*v.q):=by
    rw [sub_pos,Params.t,←div_eq_mul_inv,lt_div_iff₀ hp,←hf.1]
    unfold left B at *;linarith only [hb]
  have hu:0<(1-v.K*v.q)*x-v.q*v.B*p.t:=by
    linarith only [ha,mul_lt_mul_of_pos_left hx.1 (sub_pos.mpr v.narrow)]
  have he:(v.X p p.A-v.X p x)*(-x)=v.s*(p.A-x)*((1-v.K*v.q)*x-v.q*v.B*p.t):=by
    rw [v.view_X,v.view_X]
    unfold T;field_simp [h.A.ne',hx.2.ne];ring
  exact sub_pos.mp (pos_of_mul_pos_left (he.symm ▸ mul_pos (mul_pos v.hs (sub_pos.mpr (hx.2.trans h.A))) hu) (neg_nonneg.mpr hx.2.le))
theorem pressure (m:Plane) (ht:tr (v.rf p) m=0):
    m.2*v.L p*(v.map p m).2=(m.1+v.z p*m.2)^2+det (v.rf p) m:=by
  have hd:=Pole.Shore.raw_det (v.invert p) m ht
  rw [rf,Pole.Shore.raw_trace] at ht
  rw [rf,hd,v.view]
  dsimp only [invert,A,left,j,z] at ht ⊢
  linear_combination -m.2*v.q*v.L p*ht
theorem first_neg (hl:0<v.L p) (m:Plane) (he:vel (v.rf p) m=0) (ht:tr (v.rf p) m=0)
    (hd:0<det (v.rf p) m) (hh:0<(v.map p m).2):m.1<0:=by
  have hu:=add_pos_of_nonneg_of_pos (sq_nonneg (m.1+v.z p*m.2)) hd
  rw [←v.pressure m ht,mul_assoc] at hu
  have hv:=pos_of_mul_pos_left hu (mul_pos hl hh).le
  rw [rf,v.old] at he
  have hj:m.1*m.2+1=0:=congrArg Prod.snd he
  exact neg_of_mul_neg_left (by linarith only [hj]) hv.le
end Deck
end Chambers.Skies.Median.Haven