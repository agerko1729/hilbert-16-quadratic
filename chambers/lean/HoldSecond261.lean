import HoldView261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold
open Rich (m u w L cap surplus X)
open Glide (K)
open FourCycles.Focus.General (mode factor twist phase)
variable {P:Base} {r:ℝ}
theorem model_S (P:Base) : model P=SecWeak.S P.a P.b P.h P.d:=by
  unfold model;rw [←P.op_eq];simp [Base.W,Base.op,Base.a,Base.b,Base.h,Base.d]
theorem model_mark (P:Base):Hopf.first (model P) 0= -P.first:=by
  unfold model;rw [←P.op_eq,P.op.value,P.op_first]
def sprout (P:Base):=P.d-P.h
theorem sprout_eq (he:P.cubic r=0):sprout P=r*u P r:=by
  unfold sprout;rw [scale_mark he];ring
theorem blossom (hf:P.first=0) : P.d*(1+P.b)+K P*sprout P=0:=by
  unfold sprout K
  unfold Base.first SecWeak.ell at hf
  linear_combination hf
theorem tilts (hd:0<P.d) (hr:P.cubic r=0) (hf:P.first=0)
    (hc:0<cap P r) (hs:0≤surplus P r) (hu:0<u P r):
    sprout P≠0 ∧ 0<3+P.d/sprout P:=by
  have hb:0<1+P.b:=by
    unfold cap L at hc;unfold u w at hu
    linarith only [hu,hc]
  have he:=blossom hf
  have hq:sprout P≠0:=by
    intro hz;rw [hz,mul_zero,add_zero] at he
    exact (mul_pos hd hb).ne' he
  refine ⟨hq,?_⟩
  rcases lt_or_gt_of_ne hq with hn|hp
  swap
  · exact add_pos (by norm_num) (div_pos hd hp)
  have hn':r<0:=neg_of_mul_neg_left ((sprout_eq hr) ▸ hn) hu.le
  have hu': -P.d*r≤u P r:=by
    unfold surplus m at hs
    nlinarith only [hs,sq_nonneg (P.d+r)]
  by_cases hv:1≤r^2
  · have hz: P.d≤ -sprout P:=by
      rw [sprout_eq hr]
      nlinarith only [mul_le_mul_of_nonneg_left hv hd.le,mul_le_mul_of_nonneg_left hu' (neg_nonneg.mpr hn'.le)]
    have h: -1≤P.d/sprout P:=(le_div_iff_of_neg hn).mpr (by linarith only [hz])
    linarith only [h]
  have hh:P.a≤2+P.b:=by unfold u w at hu';linarith only [hu',lt_of_not_ge hv]
  have hz:P.d/sprout P= -K P/(1+P.b):=by
    apply (div_eq_div_iff hq hb.ne').mpr
    linarith only [he]
  rw [hz]
  have he': -3< -K P/(1+P.b):=(lt_div_iff₀ hb).mpr (by unfold K;linarith only [hh])
  linarith only [he']
theorem sign_second (hd:0<P.d) (hf:P.first=0) (hq:sprout P≠0)
    (ht:0<3+P.d/sprout P) (hv:0<meter P):Hopf.second (model P) 0<0:=by
  have he:Hopf.first (model P) 0=0:=by rw [model_mark,hf,neg_zero]
  have hx:P.d*X P=K P:=by unfold X;field_simp
  have hb:P.b= -1-X P*sprout P:=by
    apply mul_left_cancel₀ hd.ne'
    linear_combination blossom hf+(sprout P)*hx
  have ha:P.a=3+(P.d+2*sprout P)*X P:=by
    unfold K at hx;rw [hb] at hx;linear_combination -hx
  let C:=mode (field (model P)) 0
  have hc:C=⟨0,1-P.a,sprout P,-1,-P.d,-P.b⟩:=by
    unfold C;rw [model_S,SecWeak.modeS];rfl
  have hj:factor C= -P.d/sprout P:=by simp [factor,hc,hq]
  have hk:twist C=4*(sprout P)^3*meter P:=by
    rw [reading hd.ne',hf,zero_div,add_zero,←hx]
    unfold twist phase;rw [hc];dsimp only
    rw [hb,ha];ring
  have heq:Hopf.second (model P) 0= -P.d*(sprout P)^2*(5+P.d/sprout P)*meter P/48:=by
    rw [(Hopf.higher_formula he).1]
    change factor C*(5-factor C)*twist C/192=_
    rw [hj,hk];field_simp;ring
  rw [heq]
  have hg:0<5+P.d/sprout P:=by linarith only [ht]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_neg_of_pos hd) (sq_pos_of_ne_zero hq)) hg) hv) (by norm_num)
end Chambers.Sct.Hold