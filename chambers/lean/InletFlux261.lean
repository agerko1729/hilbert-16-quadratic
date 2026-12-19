import InletFrost261
import InletCoast261

/-! An integrating factor for the weak marked multiplier. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
open Chambers.Sct.Inlet.Hit (Y Q)
variable (a:Sheet) {z:ℝ→Plane}
def knotRate:= -a.Z/(a.q*(a.w-1))
def knotGain:=a.P-a.knotRate*a.q
def J (p:Plane):=(Real.log (gap a.v p)/a.v-Real.log (gap a.u p)/a.u)/(a.v-a.u)
def entropy (p:Plane):=(a.P-a.knotRate*a.q)*Real.log (Y p)+a.knotRate*Real.log (a.wall p)-a.knotRate*a.σ 0*a.J p
def sinkRate (p:Plane):=a.knotGain*p.2^2/Y p + a.knotRate*a.σ 0*(Q p)^2/(gap a.u p*gap a.v p*a.wall p)
theorem kres (h:a.Valid) (k:a.Inner):a.knotRate*(a.q*(a.w-1))= -a.Z:=
  div_mul_cancel₀ _ (mul_pos h.1.1 (sub_pos.mpr (k.2.2.trans h.sorted.2.1))).ne'
theorem highW (h:a.Valid) (k:a.Inner):0<a.P*a.w+a.B:=by
  unfold P B
  linarith only [h.1.1,mul_pos h.1.1 (sub_pos.mpr h.sorted.2.1),mul_pos h.1.1 (sub_pos.mpr k.2.1),
    k.2.2.trans h.sorted.2.1]
theorem kgain (h:a.Valid) (k:a.Inner):0<a.knotGain:=by
  have he:a.knotGain*(a.w-1)=a.P*a.w+a.B:=by
    unfold knotGain
    have hh:=a.kres h k
    unfold Z at hh;linarith only [hh]
  exact pos_of_mul_pos_left ((a.highW h k).trans_eq he.symm) (sub_nonneg.mpr (k.2.2.trans h.sorted.2.1).le)
theorem dJ (h:a.Valid) (k:a.Inner) (hp:z s∈a.strip) (hz:HasDerivAt z (vel (a.F 0) (z s)) s):
    HasDerivAt (a.J ∘ z) (-Y (z s)*Q (z s)/(gap a.u (z s)*gap a.v (z s))) s:=by
  have dy:HasDerivAt (fun t=>(z t).2) _ _:=hz.snd
  rw [a.transverse] at dy
  have dY:HasDerivAt (Y ∘ z) (Q (z s)) s:=dy.const_add 1
  have du (i:ℝ):HasDerivAt (gap i ∘ z) _ _:=((dY.const_mul i).const_sub 1)
  have hu:gap a.u (z s)≠0:=(k.gaps hp).1.ne'
  have hv:gap a.v (z s)≠0:=(k.gaps hp).2.ne
  refine (((((du a.v).log hv).div_const a.v).fun_sub (((du a.u).log hu).div_const a.u)).div_const (a.v-a.u)).congr_deriv ?_
  simp only [comp_apply]
  field_simp [h.unz.1,h.unz.2.1,(sub_pos.mpr h.sorted.1).ne']
  unfold gap Y;ring
theorem rate_eq (h:a.Valid) (k:a.Inner) (hy:Y p≠0):
    a.knotGain*Q p/Y p + a.knotRate*a.drift p = tr (a.F 0) p + a.knotGain*p.2^2/Y p:=by
  have he:=a.kres h k
  field_simp
  simp [F,tr,drift,Y,Q,knotGain,P]
  unfold Z P at he
  linear_combination -p.2*(1+p.2)*he
theorem dentropy (h:a.Valid) (k:a.Inner) (hp:z s∈a.strip) (hw:0<a.wall (z s)) (hz:HasDerivAt z (vel (a.F 0) (z s)) s):
    HasDerivAt (a.entropy ∘ z) (tr (a.F 0) (z s)+a.sinkRate (z s)) s:=by
  have hy:0<Y (z s):=(one_div_pos.mpr (one_pos.trans k.2.2)).trans hp.1
  have hu:gap a.u (z s)≠0:=(k.gaps hp).1.ne'
  have hv:gap a.v (z s)≠0:=(k.gaps hp).2.ne
  have dy:HasDerivAt (fun t=>(z t).2) _ _:=hz.snd
  rw [a.transverse] at dy
  have dY:HasDerivAt (Y ∘ z) (Q (z s)) s:=dy.const_add 1
  have hd:=((dY.log hy.ne').const_mul a.knotGain).fun_add (((a.rate_wall hz).log hw.ne').const_mul a.knotRate)
  refine (hd.fun_sub ((a.dJ h k hp hz).const_mul (a.knotRate*a.σ 0))).congr_deriv ?_
  unfold sinkRate side
  rw [←add_assoc,←a.rate_eq h k hy.ne']
  have he:(vel (a.F 0) (z s)).2=Q (z s):=a.transverse _ _
  have ha:Q (z s)=Y (z s)*a.wall (z s)+gap a.u (z s)*gap a.v (z s):=he.symm.trans (a.wet _ _)
  simp only [comp_apply]
  rw [he,ha]
  field_simp;ring
end Sheet
end Chambers.Sct.Inlet
