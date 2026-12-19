import PorticoPort261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Data
open FourCycles.Focus.General (mode D4 D6 D8 factor gain twist)
variable {u:Data}
def heat (u:Data):=signal u 0
lemma heat_eq:heat u=(b u-1)/2-d u:=by simp [heat,signal]
structure Tower (u:Data):Prop where
  base:Open u
  up:0<a u
  flat:score u=0
  low: -(1/5) ≤heat u
  high:heat u<0
def quad (u:Data):=mode (field (model u)) 0
namespace Tower
variable (h:Tower u)
include h
lemma hearth:Hearth (model u) 0:=Data.hearth h.base h.up.ne' (tight h.flat h.up.ne' h.high.ne)
lemma c_eq:c u= -a u:=by have he:=h.flat;unfold score at he;linarith only [he]
lemma first':D4 (quad u)=0:=(mul_eq_zero.mp (first.trans h.flat)).resolve_left (by norm_num)
lemma ratio':FourCycles.Focus.General.factor (quad u)=1/(-heat u):=by
  rw [quad,modal,FourCycles.Focus.General.factor]
  change (if a u+c u=0 then (b u+2*((1-b u)/2))/(d u+(1-b u)/2) else _)=_
  rw [ite_eq_left (show a u+c u=0 from h.flat),heat_eq]
  congr 1 <;>ring
lemma factor_pos:0<FourCycles.Focus.General.factor (quad u):=by rw [h.ratio'];exact one_div_pos.mpr (neg_pos.mpr h.high)
lemma phase_pos:0<twist (quad u):=by
  have he:twist (quad u)=4*a u*(-heat u)^3:=by
    rw [heat_eq,quad,modal];simp [twist,FourCycles.Focus.General.phase,h.c_eq];ring
  rw [he];exact mul_pos (mul_pos (by norm_num) h.up) (pow_pos (neg_pos.mpr h.high) 3)
lemma second_neg (hh: -(1/5)<heat u):D6 (quad u)<0:=by
  have hn:5<FourCycles.Focus.General.factor (quad u):=by rw [h.ratio',lt_div_iff₀ (neg_pos.mpr h.high)];linarith only [hh]
  rw [(FourCycles.Focus.General.D6_D8 h.first').1]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h.factor_pos (sub_neg.mpr hn)) h.phase_pos) (by norm_num)
lemma highest (hh:heat u= -(1/5)):D6 (quad u)=0 ∧ 0<D8 (quad u):=by
  have hv:FourCycles.Focus.General.factor (quad u)=5:=by rw [h.ratio',hh];norm_num
  obtain ⟨hs,ht⟩:=FourCycles.Focus.General.D6_D8 h.first'
  have hg:0<FourCycles.Focus.General.gain (quad u):=by
    have hd:d u=(b u-1)/2+1/5:=by rw [heat_eq] at hh;linarith only [hh]
    have hm:=testing.mp h.base (0,1) (by simp)
    unfold test at hm;rw [h.c_eq] at hm
    unfold FourCycles.Focus.General.gain
    rw [hv,quad,modal]
    simp only [FourCycles.Focus.General.multiplier,h.c_eq,hd]
    rcases le_total (b u) 0 with hb|hb
    · nlinarith only [hb,sq_nonneg (a u),sq_nonneg (b u)]
    nlinarith only [hb,hm]
  refine ⟨by rw [hs,hv];ring,?_⟩
  rw [ht]
  exact div_pos (mul_pos (mul_pos h.factor_pos h.phase_pos) hg) (by norm_num)
lemma neutral_free (hb:Border f (model u)) (hc:¬circuit (model u)) (ho:Solo f) (hn:¬Known f):¬neutral (model u):=by
  by_cases he:Branded (model u) 0
  · apply (he.check ?_).2
    intro v _
    have hj:=meter_scale 1 u v
    simp only [one_smul,h.flat,mul_zero] at hj;exact hj.le
  exact (hn (aurora (hb.roomy ho h.hearth (grove (yard h.base) hc trace) hc he) h.base hc ho h.flat.ge)).elim
end Tower
end Data
end Chambers.Portico
