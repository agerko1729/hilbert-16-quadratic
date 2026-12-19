import WakeGuard261
import WakeTouch261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Wake
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {w:Site→Plane} {x y z:ℝ} {c:Knot v}

open Inlet (Sheet)
variable {a:Sheet} {p:Params}

def cap (q A:ℝ):=A^2/(4*q)
theorem Shore.ceiling (h:Shore v):0<v.2.2.2 ∧ v.2.2.2<cap v.1.1 v.2.1 ∧
    -cap v.1.1 v.2.1-v.1.2*v.2.1<v.2.2.1 ∧ v.2.2.1<0:=by
  let p:=decode v
  have ha:1<p.A:=h.high.bound.2.1
  have hd:p.indefinite:=h.high.mode
  have hq:=hd.2.2.1
  have hc:=hd.2.1
  have he:p.e+2*p.A*p.C<0:=h.toWater.elastic
  have h₁:p.e<0:=by linarith only [he,mul_pos hd.1 hc]
  obtain ⟨_,k⟩:=h.toWater.peak
  have hj:p.j=(1+p.q)*p.t^2-p.C*p.A^2-p.e*p.A:=Fade.ja (focus k h.weak).2
  have ht:0≤(1+p.q)*p.t^2:=by positivity
  have h₂:0<p.j:=by linarith only [hj,ht,mul_neg_of_neg_of_pos he hd.1,mul_pos hc (sq_pos_of_pos hd.1)]
  obtain ⟨y,hy,hh⟩:=h.wet
  have hb: -1<y:=lt_of_not_ge fun hn=>hh.not_gt (h.high.low hn)
  let x:=p.xNull y
  have hp:0<x:=div_pos_of_neg_of_neg (neg_neg_of_pos hd.1) (mul_neg_of_pos_of_neg (Form.high hd) hy)
  change p.q*x^2+(1-p.A+y)*x+p.C*y^2+p.e*y+p.j<0 at hh
  have hu:p.q*x^2-p.A*x+p.j<0:=by
    linarith only [hh,mul_pos (show 0<1+y by linarith only [hb]) hp,mul_pos_of_neg_of_neg h₁ hy,mul_pos hc (sq_pos_of_neg hy)]
  have h₃:p.j<cap p.q p.A:=(lt_div_iff₀ (by positivity)).mpr (by
    linarith only [mul_neg_of_pos_of_neg hq hu,sq_nonneg (2*p.q*x-p.A)])
  change 0<p.j ∧ p.j<cap p.q p.A ∧ -cap p.q p.A-p.C*p.A<p.e ∧ p.e<0
  refine ⟨h₂,h₃,?_,h₁⟩
  apply lt_of_mul_lt_mul_right _ hd.1.le
  linarith only [hj,ht,h₃,mul_lt_mul_of_pos_left ha (h₂.trans h₃)]
variable {S:Set Site} {A C q:ℝ}
theorem compact (hs:∀u∈S,u.1.1=q ∧ u.1.2≤C ∧ u.2.1≤A ∧ Shore u):IsCompact (closure S):=by
  let K:=({q} ×ˢ Icc 0 C) ×ˢ (Icc 0 A ×ˢ (Icc (-cap q A-C*A) 0 ×ˢ Icc 0 (cap q A)))
  have hK:IsCompact K:=(isCompact_singleton.prod isCompact_Icc).prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hK.isClosed
  intro z hz
  obtain ⟨rfl,hc,ha,hh⟩:=hs z hz
  have hq:0<z.1.1:=hh.high.mode.2.2.1
  have h₁:0<z.2.1:=hh.high.mode.1
  have h₂:0<z.1.2:=hh.high.mode.2.1
  have hu:cap z.1.1 z.2.1≤cap z.1.1 A:=by unfold cap;gcongr
  obtain ⟨h₃,h₄,h₅,h₆⟩:=hh.ceiling
  have hi: -cap z.1.1 A-C*A≤z.2.2.1:=by linarith only [h₅,hu,mul_le_mul hc ha h₁.le (h₂.trans_le hc).le]
  exact ⟨⟨rfl,h₂.le,hc⟩,⟨h₁.le,ha⟩,⟨hi,h₆.le⟩,h₃.le,h₄.le.trans hu⟩
theorem carry {H G:Site→ℝ} (hu:∃ᶠ z in 𝓝 v,H z≤G z)
    (h:ContinuousAt H v) (g:ContinuousAt G v):H v≤G v:=by
  by_contra! hn
  obtain ⟨_,he,ht⟩:=(hu.and_eventually (g.eventually_lt h hn)).exists
  exact he.not_gt ht
def broad (v:Site):=2*(1+(decode v).A)*(decode v).θ≤(decode v).β
theorem broad_dark (h:Water v) (he:Keel.valueS v≤0):broad v:=by
  have hi:=Gauge.margin h.high.mode h.back he
  exact (mul_le_mul_of_nonneg_right (by nlinarith only [h.high.bound.2.1]) h.high.bound.1.2.2.2.le).trans hi.le
theorem broad_deep (h:Water v) (he:¬clear (decode v)):broad v:=by
  have hh:=le_of_not_gt (mt Or.inr he)
  have hk:=(decode v).k_gt h.high.bound.1.2.1
  have ha:=mul_pos (add_pos one_pos h.high.mode.1) h.high.bound.1.2.2.2
  unfold broad;linarith only [hh,mul_pos ha (show 0<125*(decode v).k-64 by linarith only [hk])]
theorem converge (h:∃ᶠ u in 𝓝 v,Water u ∧ broad u) (hq:0<v.1.1) (hh:v.1.1<1/3)
    (hc:0<v.1.2) (ha:1+2*v.1.1<v.2.1):Water v:=by
  have hu:1<v.2.1:=by linarith only [hq,ha]
  have hd:(decode v).indefinite:=⟨zero_lt_one.trans hu,hc,hq,hh.trans (by norm_num)⟩
  have ht:=Saddle.theta_pos _ hd
  have hk:=at_alpha hq hd.1
  have h₁:(decode v).α=0:=le_antisymm (carry (h.mono (fun _ hz=>hz.1.weak.le)) hk continuousAt_const)
    (carry (h.mono (fun _ hz=>hz.1.weak.ge)) continuousAt_const hk)
  have hg:ContinuousAt (fun u:Site=>2*(1+(decode u).A)*(decode u).θ) v:=
    (continuousAt_const.mul (continuousAt_const.add continuousAt_snd.fst)).mul (at_theta hq hd.2.2.2)
  have h₂:Excess v:=by
    have he:=carry (h.mono fun _ hz=>hz.2) hg (at_beta hq hd.1)
    unfold Excess;linarith only [he,mul_pos (add_pos one_pos hd.1) ht]
  exact ⟨⟨hd,⟨⟨hq,hh,hc.ne',ht⟩,hu,h₁.ge,h₂.le⟩,ha⟩,h₂,h₁⟩
end Chambers.Sct.Jump.Shoal.Wake
