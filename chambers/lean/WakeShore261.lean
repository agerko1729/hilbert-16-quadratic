import WakeGauge261
import WakeSheet261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Wake
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {w:Site→Plane} {x y z:ℝ} {c:Knot v}

open Inlet (Sheet)
variable {a:Sheet} {p:Params}

namespace Gauge
open Inlet.Sheet.Bow (A)
theorem H (h:a.Side) (x:ℝ):Form.H a.data x=a.q*(x-a.u)*(x-a.v)*(x-a.w):=by
  have hp:=h.good.leading
  have hb:=h.bp
  have h₁:Form.B a.data=a.B:=mul_div_cancel₀ _ hp.ne'
  have h₂:Form.C a.data=a.C:=by rw [Form.C,h₁];exact mul_div_cancel₀ _ (pow_ne_zero _ hb.ne')
  have h₃:Form.d a.data=a.Δ:=by
    rw [Form.d,h₁,h₂,show Form.P a.data=a.P from rfl]
    simp only [Sheet.data];field_simp;ring
  rw [Form.H,h₁,h₂,h₃,show a.data.q=a.q from rfl]
  unfold Sheet.B Sheet.C Sheet.Δ;ring
theorem wet (h:a.Side):Wet (recode a.data):=by
  obtain ⟨x,hx,hy⟩:=exists_between h.good.sorted.1
  have ht:=hy.trans h.split.1
  have hh:=Form.identity (mode h) (root h) ht.ne
  rw [H h] at hh
  have hi:0<a.q*(x-a.u)*(x-a.v)*(x-a.w):=mul_pos_of_neg_of_neg
    (mul_neg_of_pos_of_neg (mul_pos h.good.1.1 (sub_pos.mpr hx)) (sub_neg.mpr hy))
    (sub_neg.mpr (ht.trans h.split.2.1))
  exact ⟨_,div_neg_of_pos_of_neg (mode h).1 ht,
    neg_of_mul_neg_right (hh.trans_lt (mul_neg_of_neg_of_pos (sub_neg.mpr (ht.trans one_pos)) hi)) (by positivity)⟩
theorem back (h:a.Side) (hs:A a+a.v<0):0<a.data.β:=by
  apply pos_of_mul_pos_left _ (sq_nonneg a.B)
  rw [Sheet.Bow.β h]
  exact mul_pos (mul_pos h.good.1.1 (Sheet.Bow.side_sign h hs).1) (add_pos (Sheet.Bow.pos h) h.split.2.1)
theorem margin (hp:p.indefinite) (hb:0<p.β) (hs:Fade.score p≤0):(1+p.A)^2*p.θ<p.β:=by
  have hk:0<p.k:=sub_pos.mpr hp.2.2.2
  have ha:=hp.1
  have hf:p.f p.p<1/(1+p.A)^2:=by
    unfold Params.f Params.p
    field_simp
    unfold Params.k
    linarith only [mul_pos ha hp.2.2.1]
  have hh:=((div_lt_div_iff₀ hb (by positivity)).mp ((sub_nonpos.mp hs).trans_lt hf))
  linarith only [hh]
theorem equality (h:a.Side) (hs:A a+a.v<0) (he:a.q=1/3):Sheet.Bow.safe a:=by
  obtain ⟨hr,h₁⟩:=Sheet.Bow.rate h
  have hm:0<Sheet.Bow.M a:=(Sheet.Bow.side_sign h hs).1
  have hv:=h.un
  have hu:=h.split.1
  have ha:=Sheet.Bow.pos h
  have ht:=Sheet.Bow.equal h
  unfold Sheet.P Sheet.B at ht
  rw [he] at ht
  have hl: ( -(A a+a.v))+( -(A a+a.u))<3*A a:=by linarith only [ht,h.split.2.2]
  have hg:0< ( -(A a+a.v))+( -(A a+a.u)):=by linarith only [hs,h.good.sorted.1]
  have hb:4*Sheet.Bow.M a<9*(A a)^2:=by
    unfold Sheet.Bow.M
    linarith only [sq_nonneg (a.u-a.v),(sq_lt_sq₀ hg.le (by positivity)).mpr hl]
  right;right
  have hd:0<a.w*a.u*a.v:=mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h.split.2.1 hv) hu
  unfold Sheet.Bow.D Sheet.Bow.Q Sheet.Bow.L
  rw [he];norm_num
  linarith only [hb,hd,mul_lt_mul_of_pos_right h₁ hm,sq_nonneg (A a)]
theorem depth (h:a.Side) (hs:A a+a.v<0) (he:¬Sheet.Bow.safe a):a.q<1/3 ∧ 2<A a ∧ Excess (recode a.data):=by
  have hg:=he
  unfold Sheet.Bow.safe at hg;push Not at hg
  have hq:=hg.1.lt_of_ne (fun he'=>he (equality h hs he'))
  have hb:=Sheet.Bow.equal h
  have ha:2<A a:=by
    apply lt_of_mul_lt_mul_right _ h.good.leading.le
    rw [hb];unfold Sheet.P;linarith only [hq,hg.2.1]
  refine ⟨hq,ha,?_⟩
  have hh:=le_of_not_gt (mt (Sheet.Bow.ratio h).mpr hg.2.2.not_gt)
  have hk:=a.data.k_gt hq
  change (1+a.data.A)*a.data.θ<a.data.β
  linarith only [hh,mul_pos (mul_pos (add_pos one_pos (mode h).1) (Saddle.theta_pos _ (mode h)))
    (show 0<125*a.data.k-32 by linarith only [hk])]
theorem shore (h:a.Side) (hs:A a+a.v<0) (hg:a.sign≤0 ∨ ¬Sheet.Bow.safe a):Shore (recode a.data):=by
  have hp:=mode h
  have ht:=Saddle.theta_pos _ hp
  have hb:=back h hs
  obtain ⟨hq,ha,he⟩:a.q<1/3 ∧ 1+2*a.q<A a ∧ Excess (recode a.data):=by
    rcases hg with hh|hh
    · obtain ⟨hq,ha⟩:=narrow h hh
      have h₁:=margin hp hb (le_of_not_gt (mt (positive h hb).mp hh.not_gt))
      refine ⟨by linarith only [hq],by linarith only [ha,mul_pos h.good.1.1 (Sheet.Bow.pos h)],?_⟩
      change (1+a.data.A)*a.data.θ<a.data.β
      linarith only [h₁,mul_pos (mul_pos hp.1 (add_pos one_pos hp.1)) ht]
    obtain ⟨hq,ha,he⟩:=depth h hs hh
    exact ⟨hq,by linarith only [hq,ha],he⟩
  have hw:High a.data:=⟨hp,⟨⟨hp.2.2.1,hq,hp.2.1.ne',ht⟩,by change 1<A a;linarith only [ha,h.good.1.1],(root h).ge,he.le⟩,ha⟩
  exact ⟨⟨hw,he,root h⟩,wet h⟩
end Gauge
end Chambers.Sct.Jump.Shoal.Wake
