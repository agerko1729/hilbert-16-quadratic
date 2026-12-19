import SkiesSycamoreWeather261
import AscendValeRoute261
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


open Bautin.Sky.Press (Gains stroke bill levy payment edit_rate stem)
open Sycamore (Weather)
theorem reset {k:Base} (h:Area p) (hc:p.C<0) (hg:Gains p (-k)):Cypress.pushes p k 1:=by
  intro v
  let b:=( -k).2.1-(stroke p (-k)*(V p).2.1+bill p (-k))
  let c:=( -k).2.2-(stroke p (-k)*(V p).2.2+bill p (-k))
  have hu:stroke p (-k)= -stroke p k:=by unfold stroke;exact neg_div ..
  refine ⟨Yew.addscaled (Yew.rim v h) (Yew.rim v h) (stroke p k) 0,min b c,
    lt_min (sub_pos.mpr hg.1) (sub_pos.mpr hg.2),fun y hy=>?_⟩
  have hh:=edit_rate v h k hy
  dsimp only at hh
  simp only [Dune.Course.Lift.act,Dune.Course.signal,Yew.addscaled,Yew.rim,zero_mul,add_zero]
  rw [hh,neg_one_mul]
  have hj:=payment v h hc (-k) hy
  have hl: min b c*(1+y)≤b*y+c:=by linarith only [min_le_right b c,mul_le_mul_of_nonneg_right (min_le_left b c) hy.le]
  apply hl.trans
  unfold b c
  rw [hu] at hj ⊢
  change (-k.2.1- _)*y+(-k.2.2- _)≤_
  linarith only [hj]
theorem wind (h:Area p) (hc:p.C<0) (hk:0<κ p) (hd:1/off p<d) (he:1/off p<e):
    Weather p D (loc p x) (pull p d e).2:=by
  let k:=(pull p d e).2
  have hs:stroke p (-k)= -1:=by
    unfold stroke k;rw [Yew.pull_eq]
    exact neg_div_self (stem h).ne
  have hg:Gains p (-k):=by
    unfold Gains bill;rw [hs,neg_one_mul (κ p),abs_neg,abs_of_pos hk]
    unfold k;rw [Yew.pull_eq]
    have h₁:=mul_lt_mul_of_pos_left hd hk
    have h₂:=mul_lt_mul_of_pos_left he hk
    rw [mul_one_div] at h₁ h₂
    constructor <;> dsimp <;>linarith only [h₁,h₂]
  have hh:Continuous (fun u:Point×Base=>(code (fit p u.1.2),-u.2)):=by
    unfold code Ascend.base fit;fun_prop
  filter_upwards [(hh.tendsto (loc p x,k)).eventually (Vale.gain_near h hg)] with w hw hp _
  exact reset hp hc hw
variable {a:Base→Plane}
theorem release (hp:Area p) (hq:0<p.q) (hg:p.C<0) (hs:AnalyticAt ℝ a (base p))
    (hc:Cross p (a (base p)) x) (ht:p.field.trace (a (base p))<0) (hd:deriv (Confinement.delta p.field (a (base p))) x≤0)
    (hy:y∈Ioo (0:ℝ) 1) (hv:well p y<0):
    let D:=gapD p a
    let w:=loc p x
    ∃(d e:ℝ)(g:Decline D w (pull p d e)),part p y+e*y-d<0∧
      HasDerivAt (fun t=>(g.path (w,t)).2) (pull p d e).2 0∧Weather p D w (pull p d e).2:=by
  rcases hd.eq_or_lt with hd|hd
  · exact Sycamore.neutral_step hp hq hs hc ht hd hy hv
  have hf:=(hp.mode hc ht hd.le).resolve_right (fun e=>hq.not_ge e.2.2.1.le)
  have hk:0<κ p:=div_pos ((div_pos_iff_of_pos_right (add_pos zero_lt_one hp.pos)).mp hf.2.2.1) hp.pos
  have hD:AnalyticAt ℝ (gapD p a) (loc p x):=(regular_ray (fit_reg p).contDiffAt.analyticAt hs hc.ray hc.zero).1
  have hr:col (gapD p a) rad (loc p x)<0:=(Ascend.radial hD.differentiableAt).symm.trans_lt hd
  obtain ⟨e,he⟩:=exists_gt (1/off p)
  obtain ⟨d,hd⟩:=exists_gt (max (1/off p) (part p y+e*y))
  obtain ⟨g,h₁⟩:=simple_decline (pull p d e) hD hr
  exact ⟨d,e,g,sub_neg.mpr ((le_max_right ..).trans_lt hd),h₁,wind hp hg hk ((le_max_left ..).trans_lt hd) he⟩
end Chambers.Skies.Median.Haven.Rowan