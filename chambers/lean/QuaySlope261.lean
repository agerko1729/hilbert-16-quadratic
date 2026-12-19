import QuayBridge261
import NeutralCritical261

/-! Analytic upward transitions, including contacts
    whose third derivative might vanish. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Quay
open FourCycles Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
open Ascend.Basin.Vale (Pin echo)
variable {p:Params} {m:Plane} {x y s t l r L I J:ℝ} {a:Patch→Plane} {u v d:Patch} {f:Coeff}
open Sct.Jump (Site Node F decode D dr dr_eq Hit returns window)
open Sct.Jump.Shoal.Keel (Shelf Visits)
open Sct.Jump (B Knot)
open Sct.Jump.Wire.Flex (Panel)
variable {c:Knot v} {z:ℝ}
open Sct.Jump.Reed (lane begin analytic derivative)
open Sct.Jump (scalar)
open Sct.Jump.Reed (edge alpha value)
open FourCycles.Restoration Ascend.Motion
open ChamberSourceVariation (ray)
open Sct.Jump (g g₀ g_smooth view_eq ratio_eq cols)
open Sct.Jump (Guide Rising tune tune_zero)
open Sct.Jump.Shoal.Keel (line line_move linear speed rising descend)

namespace Merger
variable {g:ℝ→ℝ}
def Before (g:ℝ→ℝ) (x:ℝ):=∀ᶠ t in 𝓝[<] x,g t<0
def After (g:ℝ→ℝ) (x:ℝ):=∀ᶠ t in 𝓝[>] x,0<g t
theorem slope (h:AnalyticAt ℝ g x) (hz:g x=0) (hd:deriv g x=0) (hl:Before g x) (hr:After g x):
    ∀ᶠ t in 𝓝 x,0≤deriv g t:=by
  obtain ⟨l,r,hx,hh⟩:=mem_nhds_iff_exists_Ioo_subset.mp
    ((h.eventually_analyticAt.and (Unfold.critical h)).and
      ((eventually_nhdsWithin_iff.mp hl).and (eventually_nhdsWithin_iff.mp hr)))
  have up {s t:ℝ} (hs:l<s) (ht:t<r) (hst:s<t) (he:g s<g t):∃y∈Ioo s t,0<deriv g y:=by
    have hy (y:ℝ) (h:y∈Icc s t):AnalyticAt ℝ g y:=(hh ⟨hs.trans_le h.1,h.2.trans_lt ht⟩).1.1
    obtain ⟨y,hY,hu⟩:=exists_deriv_eq_slope g hst (fun y he=>(hy y he).continuousAt.continuousWithinAt)
      (fun y he=>(hy y (Ioo_subset_Icc_self he)).differentiableAt.differentiableWithinAt)
    exact ⟨y,hY,hu.trans_gt (div_pos (sub_pos.mpr he) (sub_pos.mpr hst))⟩
  have hc {s t:ℝ} (hs:l<s) (ht:t<r):ContinuousOn (deriv g) (Icc s t):=fun y hy=>
    (hh ⟨hs.trans_le hy.1,hy.2.trans_lt ht⟩).1.1.deriv.continuousAt.continuousWithinAt
  filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
  by_contra! hn
  rcases lt_trichotomy t x with h|rfl|h
  · obtain ⟨y,hy,hu⟩:=up ht.1 hx.2 h (((hh ht).2.1 h).trans_eq hz.symm)
    obtain ⟨s,hs,he⟩:=intermediate_value_Icc hy.1.le (hc ht.1 (hy.2.trans hx.2)) ⟨hn.le,hu.le⟩
    have hm:=hh ⟨ht.1.trans_le hs.1,hs.2.trans_lt (hy.2.trans hx.2)⟩
    exact (hm.2.1 (hs.2.trans_lt hy.2)).ne ((hm.1.2 he).trans hz)
  · exact hn.ne hd
  obtain ⟨y,hy,hu⟩:=up hx.1 ht.2 h (hz.trans_lt ((hh ht).2.2 h))
  obtain ⟨s,hs,he⟩:=intermediate_value_Icc' hy.2.le (hc (hx.1.trans hy.1) ht.2) ⟨hn.le,hu.le⟩
  have hm:=hh ⟨(hx.1.trans hy.1).trans_le hs.1,hs.2.trans_lt ht.2⟩
  exact (hm.2.2 (hy.1.trans_le hs.1)).ne' ((hm.1.2 he).trans hz)

def weight (g:ℝ→ℝ) (M t:ℝ):=Real.exp (M*t)*g t
theorem weight_rate (hg:AnalyticAt ℝ g t) (M:ℝ):
    deriv (weight g M) t=Real.exp (M*t)*(deriv g t+M*g t):=by
  unfold weight
  rw [((((hasDerivAt_id' t).const_mul M).exp).fun_mul hg.differentiableAt.hasDerivAt).deriv]
  ring
theorem strong (h:AnalyticAt ℝ g x) (hz:g x=0) (hd:deriv g x=0) (hl:Before g x) (hr:After g x) (M:ℝ):
    ∀ᶠ t in 𝓝 x,0≤deriv g t+M*g t:=by
  have hu:AnalyticAt ℝ (weight g M) x:=by
    have hh:AnalyticAt ℝ (fun t:ℝ=>Real.exp (M*t)) x:=by apply ContDiffAt.analyticAt;fun_prop
    exact hh.mul h
  have he:=slope hu (by simp [weight,hz]) (by simp [weight_rate h,hd,hz])
    (hl.mono fun _ h=>mul_neg_of_pos_of_neg (Real.exp_pos _) h)
    (hr.mono fun _ h=>mul_pos (Real.exp_pos _) h)
  filter_upwards [he,h.eventually_analyticAt] with t ht hh
  rw [weight_rate hh] at ht
  exact nonneg_of_mul_nonneg_right ht (Real.exp_pos _)
end Merger
end Chambers.Quay
