import SkiesBirchFee261
import SkiesBirchEmber261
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

abbrev Zone:=Patch×ℝ
theorem bounds (h:Cool p) (hq:Quay p): -p.A/(4*p.q)<p.e ∧ p.e≤ |p.C+(1+p.q)*p.t^2| *p.A:=by
  have ha:=h.tall
  have ht:0<p.t:=inv_pos.mpr h.bank
  have hp:=hq.q
  constructor
  · obtain ⟨y,hy,hh⟩:=hq.between
    rw [Fence.Two.value hy.2.ne] at hh
    have hr:=neg_of_mul_neg_right hh (sq_nonneg y)
    let x:=p.xNull y
    have hx:0<x:=by unfold x;rw [p.xNull_eq];exact div_pos_of_neg_of_neg (by simpa using neg_neg_of_pos (mul_pos hq.A ht)) hy.2
    have hc:0<p.C*(y^2-p.A^2):=mul_pos_of_neg_of_neg hq.C (by
      nlinarith only [mul_pos (show 0<p.A+y by linarith only [ha,hy.1]) (sub_pos.mpr (hy.2.trans hq.A))])
    unfold Params.R at hr
    rw [←h.ceiling] at hr
    have he:p.q*x^2-p.A*x<(p.A-y)*p.e:=by
      unfold x
      unfold Ascend.ceiling at hr
      linarith only [hr,hc,mul_pos (add_pos zero_lt_one hp) (sq_pos_of_pos ht),mul_pos hx (show 0<y+1 by linarith only [hy.1])]
    rw [div_lt_iff₀ (by positivity)]
    apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr (hy.2.trans hq.A).le)
    linarith only [mul_lt_mul_of_pos_left he hp,sq_nonneg (2*p.q*x-p.A),mul_neg_of_pos_of_neg hq.A hy.2]
  rw [p.interpolate_e hq.A h.bank.ne',h.pole,sub_zero]
  refine (sub_le_self _ hq.back.le).trans ((le_abs_self _).trans ?_)
  rw [abs_mul,abs_of_neg (show 1-p.A<0 by linarith only [ha])]
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

structure Price where
  foot:ℝ
  snow:ℝ
  rain:ℝ
  pos:0<foot
  cold:snow<0
  wet:rain<0
structure Cost (a:Price) (p:Params) (y:ℝ):Prop where
  above:a.foot≤y
  low:y<1
  rain:fee p y≤a.rain
  snow:5≤Focused.strength p→dues p≤a.snow
theorem Ember.afford (h:Ember p):∃(a:Price)(y:ℝ),Cost a p y:=by
  obtain ⟨x,hx,he⟩:=(h.cool.quay h.side).between
  have hy:=neg_pos.mpr hx.2
  have hl:well p (-x)<0:=by
    rw [well_val p hy,neg_neg,neg_sq,←Fence.Two.value hx.2.ne];exact he
  rw [moss_eq h.toRest hy] at hl
  have ho:=neg_of_mul_neg_right hl (mul_pos (add_pos h.pos hy) (sq_pos_of_pos hy)).le
  have hv:=pow_pos h.cool.broad 6
  exact ⟨⟨-x,dues p,fee p (-x),hy,div_neg_of_neg_of_pos h.neg hv,div_neg_of_neg_of_pos ho hv⟩,-x,
    le_rfl,by linarith only [hx.1],le_rfl,fun _=>le_rfl⟩
variable {a:Price} {P:Params→Prop}
structure Stop (P:Params→Prop) (a:Price) (v:Deck) (p:Params) (y:ℝ):Prop where
  cost:Cost a p y
  glow:Ember p
  act:v.Active p
  stay:P p
def strip (P:Params→Prop) (a:Price) (v:Deck) (H:ℝ):Set Zone:=
  {z|z.1.2.1≤H∧Stop P a v (form z.1) z.2}
theorem compact_strip (hf:v.fit p) (H:ℝ):IsCompact (closure (strip P a v H)):=by
  let K:= |p.C+(1+p.q)*p.t^2|
  let S:=Icc 1 H ×ˢ Icc (-H/(4*p.q)) (K*H)
  let t:=fun m:Plane=>((p.q,p.C),m.1,m.2,Ascend.ceiling p m.1 m.2)
  have hc:Continuous t:=by unfold t Ascend.ceiling;fun_prop
  have hs:IsCompact (t '' S):=(isCompact_Icc.prod isCompact_Icc).image hc
  have hw:=hs.prod (isCompact_Icc (a:=a.foot) (b:=1))
  apply hw.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hw.isClosed
  rintro ⟨z,y⟩ ⟨hz,hu⟩
  refine ⟨?_,hu.cost.above,hu.cost.low.le⟩
  have h:Cool (form z):=hu.glow.cool
  have hd:=hu.act.1
  have he:(form z).q=p.q:=hd.1.symm.trans hf.1
  have hi:(form z).C=p.C:=hd.2.symm.trans hf.2
  have hh:(form z).t=p.t:=by unfold Params.t;rw [he]
  obtain ⟨h₁,h₂⟩:=bounds h hu.act.2.1
  rw [he] at h₁
  rw [he,hi,hh] at h₂
  have hq:0<p.q:=hf.1 ▸ v.tilt
  refine ⟨(z.2.1,z.2.2.1),⟨⟨h.tall.le,hz⟩,?_,h₂.trans (mul_le_mul_of_nonneg_left hz (abs_nonneg _))⟩,?_⟩
  · exact (div_le_div_of_nonneg_right (neg_le_neg hz) (by positivity)).trans h₁.le
  have he':Ascend.ceiling p z.2.1 z.2.2.1=z.2.2.2:=by
    have he':=h.ceiling
    unfold Ascend.ceiling at he' ⊢
    rwa [he,hi,hh] at he'
  exact Prod.ext (Prod.ext he.symm hi.symm) (Prod.ext rfl (Prod.ext rfl he'))
end Chambers.Skies.Median.Haven.Birch