import SkiesBirchMoss261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Birch
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)

open Vale (move wind press surge)
variable {i:ℝ}
def fee (p:Params) (y:ℝ):=moss p y/(X p)^6
def dues (p:Params):=grade p/(X p)^6
def charge (p:Params):=6*p.k/(1+p.A)
theorem width_D (i:ℝ):HasDerivAt (fun t=>X (Vale.move p (-wind p i) t)) (-p.k*X p/(1+p.A)) 0:=by
  apply ((((height_D (p:=p) i).const_mul p.k).sub_const 1).sub_const p.q).congr_deriv
  ring
theorem levy {L:ℝ→ℝ} {e:ℝ} (h:Cool p) (hd:HasDerivAt L e 0) (he:e+charge p*L 0<0):
    deriv (fun t=>L t/(X (Vale.move p (-wind p i) t))^6) 0<0:=by
  have hb:=h.broad
  have ha:=h.pos
  have hk: X (Vale.move p (-wind p i) 0)^6≠0:=by rw [Vale.stay];positivity
  have hv:HasDerivAt (fun t=>L t/(X (Vale.move p (-wind p i) t))^6) ((e+charge p*L 0)/(X p)^6) 0:=by
    apply (hd.fun_div ((width_D i).pow 6) hk).congr_deriv
    simp only [Pi.pow_apply,Vale.stay,charge]
    field_simp;ring
  rw [hv.deriv];exact div_neg_of_neg_of_pos he (pow_pos hb _)
theorem fee_D (h:Cool p) (hi:0 ≤ i) (hy:i<y) (hz:y<1) (hg:grade p<0) (hd:moss p y<0):
    deriv (fun t=>fee (Vale.move p (-wind p i) t) (step p y t)) 0<0:=by
  have ha:=h.tall
  have hw:=hi.trans_lt hy
  have hk:2/3<p.k:=by unfold Params.k;linarith only [h.low]
  have hc:0<damping p y+charge p:=by
    unfold damping charge
    field_simp
    nlinarith only [ha,hk,hw,hz,mul_pos (sub_pos.mpr ha) (sub_pos.mpr hk),
      mul_pos hw (sub_pos.mpr hk)]
  have hp:press p i<0:=div_neg_of_neg_of_pos hg (by positivity)
  apply levy h (moss_D h hi hw)
  rw [step_zero,Vale.stay]
  linarith only [mul_neg_of_pos_of_neg hc hd,
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hp (sub_pos.mpr hy)) (add_pos h.pos hw)]
theorem dues_D (h:Cool p) (hi:0≤ i) (he:i<1) (hg:grade p<0) (hs:5≤Focused.strength p):
    deriv (fun t=>dues (Vale.move p (-wind p i) t)) 0<0:=by
  have ha:=h.tall
  have hw:0<p.A+i:=by linarith
  have hv: -1<Vale.qsign p:=by unfold Vale.qsign Params.k;linarith only [h.left,mul_pos h.left h.pos]
  have hu: -(p.A+i)<Vale.qsign p*(1-i):=by
    linarith only [hi,ha,mul_lt_mul_of_pos_right hv (sub_pos.mpr he)]
  have hh:2*X p+1<6*p.k*(1+p.A):=by
    unfold X;linarith only [h.left,h.k_pos,mul_pos h.k_pos h.pos]
  have hm:2*X p*(p.A+i)-Vale.qsign p*(1-i)<6*p.k*(1+p.A)*(p.A+i):=by
    linarith only [hu,mul_lt_mul_of_pos_right hh hw]
  apply levy h (Vale.Birch.grade_rev h hi)
  rw [Vale.stay,surge,charge]
  field_simp
  linarith only [mul_lt_mul_of_neg_right hm hg,mul_nonneg (mul_nonneg h.away.le (sub_nonneg.mpr hs)) hw.le]
end Chambers.Skies.Median.Haven.Birch