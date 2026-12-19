import SkiesJetKnot261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Jet.Table
variable (P:Table) {x:ℝ} {z:Plane}
def den (z:Plane):=(P.taper z.1)^2+z.2^2
def arm (z:Plane):=P.link z.1*P.taper z.1/P.den z
def reach (e:ℝ) (z:Plane):=(P.h₁ z.1-e*(z.1-1)+P.h₂ z.1*z.2-
    (P.damp z.1+P.k*z.2)*P.arm z+P.h₀ z.1*z.2/P.den z)/z.1
def lift (e:ℝ) (z:Plane):Plane:=(P.arm z,P.reach e z)
theorem den_pos (hz:z.1∈Ioc 0 P.B) (he:z≠(1,0)) : 0<P.den z := by
  rcases eq_or_ne z.2 0 with hu|hu
  · have hj:z.1≠1:=fun hj=>he (Prod.ext hj hu)
    have hi : P.taper z.1≠0:=by
      unfold taper
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero P.kpos.ne' (sub_ne_zero.mpr hj))
        (sub_ne_zero.mpr (hz.2.trans_lt P.lt).ne)) (add_pos hz.1 P.side).ne') (pow_ne_zero _ hz.1.ne')
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hi) (sq_nonneg _)
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hu)
theorem lift_eq (ht:P.h<P.A) (hz:0<z.1) (he:P.den z≠0) (e:ℝ):
    Affine.wedge (P.lift e z) (P.dyn z)=P.wave e z:=by
  unfold Affine.wedge lift dyn reach arm wave;dsimp only
  rw [P.factor ht,P.tap]
  field_simp;unfold den;ring
theorem at_post (ht:P.h<P.A) (e:ℝ):
    P.lift e (P.B,0)=(P.db,(P.h₁ P.B-e*P.b-P.damp P.B*P.db)/P.B):=by
  have he : P.arm (P.B,0)=P.db:=by
    unfold arm den;dsimp only
    rw [←P.follow ht];simp only [zero_pow (by decide:2≠0),add_zero]
    field_simp [P.tap_neg.ne]
  simp [lift,reach,he,b]
theorem den_c (hz:0<z.1) : ContDiffAt ℝ 1 P.den z:=by
  have hd:ContDiffAt ℝ 1 (fun z:Plane=>P.taper z.1) z :=(P.tap_an hz).contDiffAt.comp _ contDiffAt_fst
  exact (hd.pow 2).add (contDiffAt_snd.pow 2)
theorem lift_c (ht:P.h<P.A) (hz:0<z.1) (he:P.den z≠0) (e:ℝ):
    ContDiffAt ℝ 1 (P.lift e) z:=by
  have H (f:ℝ→ℝ) (h:AnalyticAt ℝ f z.1):ContDiffAt ℝ 1 (fun z:Plane=>f z.1) z:=
    h.contDiffAt.comp _ contDiffAt_fst
  have hd:=P.den_c hz
  have ha:ContDiffAt ℝ 1 P.arm z:=((H _ (P.link_an ht hz)).mul (H _ (P.tap_an hz))).div hd he
  have h₁:=H _ (P.h₁_an hz)
  have h₀:=H _ (P.h₀_an hz)
  have h₃:=H _ (P.damp_an hz)
  unfold lift reach h₂;fun_prop (disch:=positivity)
theorem wave_deriv (e:ℝ) {f:ℝ→Plane} {v:Plane} (h:HasDerivAt f v x) (hx:0<(f x).1):
    HasDerivAt (fun t=>P.wave e (f t)) (P.step e (f x) v) x:=by
  have ha:HasDerivAt (fun t=>(f t).1) v.1 x:=h.fst
  have hb:HasDerivAt (fun t=>(f t).2) v.2 x:=h.snd
  have hi:=(P.df₀ _ hx).comp x ha
  have hj:=(P.df₁ _ hx).comp x ha
  have hm:=(hj.sub ((ha.sub_const 1).const_mul e)).mul hb
  apply ((hi.add hm).add ((ha.const_mul P.tau).mul (hb.pow 2))).congr_deriv
  unfold step h₂;dsimp;ring
end Chambers.Skies.Median.Jet.Table