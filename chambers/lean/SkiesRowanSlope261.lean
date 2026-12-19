import SkiesRowanSpeed261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Rowan
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.Variation (κ b₀)
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight)
open Ascend.Joint
open Ascend.Motion (col)
open Bautin.Sky.Press (V)
open FourCycles
open Yew (speed pull)
variable {m:Maps} {p:Params} {D:Point→ℝ} {u:Point} {x y d e:ℝ}

variable {t:ℝ}

open Bautin.Sky (off dip g res)
open Bautin.Sky.Pull (Q_D Qy)
open FourCycles.Confinement (c₁ c₂)
variable {v:Flight p}


def diff (p:Params) (z:ℝ):=4*p.C*z^3+p.e*z^2*(3-4*z)+(p.j-p.A*p.t)*2*z*(1-z)*(1-2*z)+
  c₁ p*(1-z)^2*(1-4*z)-4*c₂ p*(1-z)^3
def rateZ (p:Params) (z c:ℝ):= -2*c^2+(1+p.A)*c+diff p z
theorem poly_D (p:Params) (z:ℝ):HasDerivAt (poly p) (diff p z) z:=by
  have a:=hasDerivAt_id' z
  have b:=a.const_sub 1
  have h₁:=(a.pow 4).const_mul p.C
  have h₂:=((a.pow 3).const_mul p.e).mul b
  have h₃:=((a.pow 2).const_mul (p.j-p.A*p.t)).mul (b.pow 2)
  have h₄:=(a.const_mul (c₁ p)).mul (b.pow 3)
  have h₅:=(b.pow 4).const_mul (c₂ p)
  apply ((((h₁.add h₂).add h₃).add h₄).add h₅).congr_deriv
  dsimp [diff];ring
theorem down_s (h:Area p) (hq:0<p.q) (he:p.C<0) (hy:0<y) (hz:poly p (s y)=0):diff p (s y)<0:=by
  rw [poly_s p hy,div_eq_zero_iff] at hz
  have hb:=hz.resolve_right (by positivity)
  have ha:p.R y=0:=(mul_eq_zero.mp ((Fence.Two.value hy.ne').symm.trans hb)).resolve_left (by positivity)
  have hd:=derivative hy.ne' ha
  have hu:0<p.field.det (root p y):=by
    rw [root,Confinement.det_eq p hy.ne']
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos hy) (Confinement.slope_neg p (h.bounds hq) hy (.inr he.le))
  have hh:=(poly_D p (s y)).comp y (s_D hy)
  have hv:=hd.fun_div (((hasDerivAt_id' y).const_add 1).fun_pow 4) (by positivity)
  have hw:poly p ∘s =ᶠ[𝓝 y] (fun z=>Fence.Two.quartic p z/(1+z)^4):=by
    filter_upwards [eventually_gt_nhds hy] with z hz using poly_s p hz
  have hk:=hh.unique (hv.congr_of_eventuallyEq hw)
  rw [hb,zero_mul,sub_zero] at hk
  apply neg_of_mul_neg_left (b:=1/(1+y)^2) _ (by positivity)
  rw [hk]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hy) hu) (by positivity)) (by positivity)
theorem down (h:Area p) (hq:0<p.q) (he:p.C<0) (hy:y∈Icc (0:ℝ) 1) (hz:H p y 0=0):rateZ p y 0<0:=by
  simp only [H,rateZ,zero_pow two_ne_zero,mul_zero,zero_add] at hz ⊢
  rcases hy.1.eq_or_lt with rfl|h₁
  · have hA:=h.pos
    have ht:=h.t_pos
    have hc:0<c₂ p:=by unfold c₂;positivity
    simp [poly,hc.ne'] at hz
  rcases hy.2.eq_or_lt with rfl|h₂
  · simp [poly,he.ne] at hz
  have h₃:0<1-y:=sub_pos.mpr h₂
  have hu:s (y/(1-y))=y:=by unfold s;field_simp;ring
  rw [←hu] at hz ⊢
  exact down_s h hq he (div_pos h₁ h₃) hz
end Chambers.Skies.Median.Haven.Rowan