import JettyRising261
import StrandApex261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Jetty.Dock
open FourCycles (Params)
open Sct.Jump (Site F decode)
open Sct.Jump.Fade (axis paint ink tower canvas cap start)
open ChamberWeakWall (Wall)
open Ascend.Basin (code)
open Bautin (model)
variable {f:Coeff} {p:Params} {v:Site} {z:Space} {q C A b:ℝ}

def baseC (q:ℝ):= -(q*(1+q)/((1-q)*(1+2*q)^2))
def Chart (z:Space):= -1/2<z.1.1 ∧ z.1.1<0 ∧ baseC z.1.1<z.1.2 ∧ Sct.Jump.Fade.start z.1.1<z.2
theorem star_iff (ha:0<p.A) (hq:0<1+2*p.q):p.pStar<p.p ↔ Sct.Jump.Fade.start p.q<p.A:=by
  unfold Sct.Jump.Fade.start Params.pStar Params.p Params.k
  rw [div_lt_div_iff₀ (by norm_num) (by positivity),div_lt_iff₀ hq]
  constructor <;> intro h <;> linarith only [h]
theorem lower_pos (hl: -1/2<q) (hq:q<0):0<baseC q:=by
  unfold baseC
  have h₁:0<1+2*q:=by linarith
  have h₂:0<1-q:=by linarith
  apply neg_pos.mpr
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hq (by linarith)) (by positivity)
theorem theta_eq (p:Params):p.θ=p.C-baseC p.q:=by simp [Params.θ,baseC,Params.k]
theorem chart (h:Dock p):Chart (axis (code p)):=
  ⟨h.lo,h.dn,sub_pos.mp ((theta_eq p) ▸ h.theta),(star_iff h.apos h.toWall.q2).mp h.star⟩
theorem Chart.pos (h:Chart z):0<z.2:=
  (div_pos (by linarith only [h.2.1]) (by linarith only [h.1])).trans h.2.2.2
theorem Chart.bank (h:Chart z):0<1+2*z.1.1:=by linarith only [h.1]
theorem Chart.top (h:Chart z):0<1-z.1.1-z.1.1*z.2:=by linarith only [h.2.1,mul_neg_of_neg_of_pos h.2.1 h.pos]
theorem Chart.smooth (h:Chart z):AnalyticAt ℝ tower z:=by
  have hq:=h.bank
  have hk:0<1-z.1.1:=by linarith only [h.2.1]
  have hd:=h.top
  unfold tower paint cap ink ChamberWeakPath.ew ChamberWeakPath.jh Params.γ Params.t Params.k canvas
  dsimp only;apply ContDiffAt.analyticAt;fun_prop (disch:=positivity)
theorem Chart.dock (h:Chart z):Dock (decode (tower z)):=by
  let p:=decode (tower z)
  have ha:0<p.A:=h.pos
  have hq:p.q<0:=h.2.1
  have hbase:baseC p.q<p.C:=h.2.2.1
  have hi:p.q<1/3:=by linarith
  have hk:0<p.k:=by unfold Params.k;linarith only [hi]
  have hp:p.p<p.k:=by
    have hh:p.p<1:=(div_lt_one (add_pos zero_lt_one ha)).mpr (by linarith)
    unfold Params.k;linarith
  have hs:p.saddleRange:=⟨ha,hk.ne',hq.ne,h.bank.ne'⟩
  have hz:p.α=0:=by
    rw [Params.α,Ascend.height_eq hs]
    change -Ascend.Basin.Vale.depth (paint z (ink z) 0)/(1+p.A)=0
    rw [depth_paint,neg_zero,zero_div]
  have he:p.e=ChamberWeakPath.ew p p.A p.C:=rfl
  have hθ:0<p.θ:=by rw [theta_eq];exact sub_pos.mpr hbase
  have hd:0<p.k-p.q*p.A:=h.top
  have hh:=p.interpolate_e ha hs.2.2.2
  rw [hz,he,ChamberWeakPath.ew,←FourCycles.Saddle.theta_eq] at hh
  have hb:p.β=p.k*p.θ*(1+p.A)^2/(p.k-p.q*p.A):=by linarith only [hh]
  have hb':0<p.β:=by rw [hb];positivity
  have hg:p.θ=p.β*p.f p.p:=by
    rw [hb]
    unfold Params.f Params.p
    field_simp [hd.ne',mul_comm p.A p.q]
    unfold Params.k;ring
  exact ⟨⟨ha,hq.ne,h.1,hi,(lower_pos h.1 hq).trans hbase,hb',hz,hg,(star_iff ha h.bank).mpr h.2.2.2,hp⟩,hq⟩
end Chambers.Jetty.Dock