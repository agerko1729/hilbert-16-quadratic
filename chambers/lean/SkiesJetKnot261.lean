import SkiesJetCompare261
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Analytic factorization of the motion at the stationary
saddle. This avoids division by a zero velocity. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Jet.Table
variable (P:Table) {x:ℝ}
def taper (x:ℝ):=P.k*(x-1)*(x-P.A)*(x+P.v)/x^2
def link:=dslope P.h₀ P.B
theorem tap (x:ℝ):P.fire x=(x-P.B)*P.taper x:=by unfold fire taper pi G;ring
theorem tap_neg:P.taper P.B<0:=by
  unfold taper
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos P.kpos P.bpos) (sub_neg.mpr P.lt))
    (add_pos (zero_lt_one.trans P.gt) P.side)) (sq_pos_of_pos (zero_lt_one.trans P.gt))
theorem hzero (ht:P.h<P.A):P.h₀ P.B=0:=by rw [h₀,P.matched ht];ring
theorem factor (ht:P.h<P.A) (x:ℝ) : P.h₀ x=(x-P.B)*P.link x:=by
  have he:=sub_smul_dslope P.h₀ P.B x
  rw [P.hzero ht,sub_zero,smul_eq_mul] at he;exact he.symm
theorem link_eq : P.link P.B=P.h₀' P.B:=by
  rw [link,dslope_same,(P.df₀ _ (zero_lt_one.trans P.gt)).deriv]
theorem follow (ht:P.h<P.A) : P.db*P.taper P.B=P.link P.B:=by
  have he:=P.carry₁ (zero_lt_one.trans P.gt)
  rw [P.tap,P.hzero ht,←P.link_eq] at he
  have hd:P.db*P.taper P.B= -P.fireDot P.B:=by
    unfold db taper fireDot pdot
    rw [show P.B-P.A= -(P.a-P.b) by unfold a b;ring,show P.B+P.v=P.b+P.c by unfold b c;ring]
    field_simp [P.xab.ne',P.xbc.ne',(zero_lt_one.trans P.gt).ne']
  rw [hd];apply mul_left_cancel₀ (zero_lt_one.trans P.gt).ne';linarith only [he]

theorem powers (q:ℝ) (hx:0<x):AnalyticAt ℝ (fun x:ℝ=>x^q) x:=by
  have hc:AnalyticAt ℝ (fun y:ℝ=>Real.exp (Real.log y*q)) x:=
    ((analyticAt_log hx).mul analyticAt_const).rexp
  apply hc.congr;filter_upwards [eventually_gt_nhds hx] with y hy
  exact (Real.rpow_def_of_pos hy q).symm
theorem h₀_an (hx:0<x):AnalyticAt ℝ P.h₀ x:=by
  have hh:AnalyticAt ℝ P.poly4 x:=by unfold poly4;fun_prop
  exact (analyticAt_const.mul (hh.sub (analyticAt_const.mul (powers _ hx)))).div analyticAt_id hx.ne'
theorem h₁_an (hx:0<x):AnalyticAt ℝ P.h₁ x:=by
  have hh:AnalyticAt ℝ P.roof x:=by unfold roof;fun_prop
  exact analyticAt_const.mul (hh.sub (powers _ hx))
theorem link_an (ht:P.h<P.A) (hx:0<x):AnalyticAt ℝ P.link x:=by
  rcases eq_or_ne x P.B with rfl|hn
  · obtain ⟨s,hs⟩:=P.h₀_an hx
    exact ⟨_,hs.has_fpower_series_dslope_fslope⟩
  have hd:AnalyticAt ℝ (fun t=>P.h₀ t/(t-P.B)) x:=
    (P.h₀_an hx).div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hn)
  apply hd.congr
  filter_upwards [eventually_ne_nhds hn] with t he
  rw [P.factor ht,mul_div_cancel_left₀ _ (sub_ne_zero.mpr he)]
theorem tap_an (hx:0<x):AnalyticAt ℝ P.taper x:=by
  unfold taper;fun_prop (disch:=positivity)
theorem damp_an (hx:0<x):AnalyticAt ℝ P.damp x:=by
  unfold damp;fun_prop (disch:=positivity)

theorem wedge_at (ht:P.h<P.A) : 0<P.h₁ P.B-P.damp P.B*P.db:=by
  have hx:=zero_lt_one.trans P.gt
  let s:=fun x:ℝ=>P.taper x*P.h₁ x-P.damp x*P.link x
  let r:=fun x:ℝ=>P.k*P.r*(x-1)/x
  have hs:AnalyticAt ℝ s P.B:=
    ((P.tap_an hx).mul (P.h₁_an hx)).sub ((P.damp_an hx).mul (P.link_an ht hx))
  have hr:AnalyticAt ℝ r P.B:=by unfold r;fun_prop (disch:=positivity)
  have he:(fun x=>(x-P.B)*s x)=ᶠ[𝓝 P.B] (fun x=>r x*P.full.e₀ x):=by
    filter_upwards [eventually_gt_nhds hx] with x hz
    have hj:=P.residual ht hz
    rw [P.tap,P.factor ht] at hj;unfold s r;linear_combination hj
  have ha:=((hasDerivAt_id' P.B).sub_const P.B).mul hs.differentiableAt.hasDerivAt
  have hb:=hr.differentiableAt.hasDerivAt.mul (P.full.ladder.d P.B hx)
  have hc:=ha.unique (hb.congr_of_eventuallyEq he)
  simp only [sub_self,zero_mul,one_mul,add_zero,P.exact_end,mul_zero,zero_add] at hc
  have hm:r P.B>0:=div_pos (mul_pos (mul_pos P.kpos P.rpos) P.bpos) hx
  have hu:s P.B<0:=hc.trans_lt (mul_neg_of_pos_of_neg hm P.sign.endPt)
  unfold s at hu;rw [←P.follow ht] at hu
  apply pos_of_mul_neg_right _ P.tap_neg.le
  linarith only [hu]
end Chambers.Skies.Median.Jet.Table