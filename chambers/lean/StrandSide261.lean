import StrandMinimum261

/-! Move all neighboring parameters on the
    approached side of the loop together. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Wire
open FourCycles
open ChamberTimeIntegral (Column)
open ChamberEndpointVariation (Family move)

variable {f:Coeff} {u v d:Site} {a:Site→Plane} {x l r s:ℝ} {c:Knot v}
theorem conditioned (k:Peak v a) (ha:0<(decode v).α):
    ∀ᶠ w in 𝓝 v,Dry w → Well (decode w):=by
  filter_upwards [k.bound_near ha,range_near k.well.mode] with w hb hp he
  refine ⟨hp,hb,fun y hy=>(other_positive hb hy ?_).le⟩
  intro n hn hz
  exact ((he.high hp ((Ascend.evalu ..).symm.trans hz)).not_gt hn).elim

namespace Panel
variable (p:Panel v c)
def Meets (f:Coeff) (u:Site) (a:Site→Plane) (x s:ℝ):=
    ∃ᶠ w:Node in 𝓝 (x,v),(Outer a w.2 w.1 ∧ w.2∈room f u) ∧ 0≤s*p.gap w.2
theorem sides (k:Spread f u a v x):p.Meets f u a x 1 ∨ p.Meets f u a x (-1):=by
  apply frequently_or_distrib.mp
  refine k.some.mono fun w hw=>?_ 
  rcases le_total 0 (p.gap w.2) with he|he
  · left;exact ⟨hw,by simpa using he⟩
  right;exact ⟨hw,by simpa using he⟩
theorem shifts (k:Spread f u a v x) (hs:p.Meets f u a x s)
    (hd:0<s*fderiv ℝ p.gap v d):SidePush f u a v x {w | 0≤s*p.gap w} d:=by
  let H (z:Site×ℝ):=z.1+z.2 • d
  have he:H (v,0)=v:=by simp [H]
  have ha:AnalyticAt ℝ H (v,0):=by apply ContDiffAt.analyticAt;unfold H;fun_prop
  have hv:Tendsto H (𝓝 (v,0)) (𝓝 v):=by simpa only [he] using ha.continuousAt.tendsto
  let P (z:Site×ℝ):=s*p.gap (H z)
  have hp:AnalyticAt ℝ P (v,0):=by
    have hh:AnalyticAt ℝ p.gap (H (v,0)):=by rw [he];exact p.analytic
    exact analyticAt_const.mul (hh.comp ha)
  have ht:HasDerivAt (fun t:ℝ=>H (v,t)) d 0:=by
    simpa [H] using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add v
  have hk:HasDerivAt (fun t:ℝ=>P (v,t)) _ 0:=
    (p.analytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 ht he.symm).const_mul s
  refine ⟨by simp [p.zero],hs,?_⟩
  filter_upwards [gains hp (hk.deriv.symm ▸ hd),hv.eventually p.rails,hv.eventually (conditioned k.frame k.strong)]
    with z h₁ h₂ h₃ hg ht hs he
  have hz:=h₁ ht
  have hh: p.gap (H z)=0:=(p.exact_event h₂ (h₃ hs)).mp he
  simp only [P,hh,H,zero_smul,add_zero,mul_zero] at hz
  exact hz.not_ge hg

theorem positive (h:Floor f u v) (k:Spread f u a v x) (hi:circuit (F v))
    (hs:p.Meets f u a x 1) (hj:0<fderiv ℝ p.gap v B.2):False:=by
  obtain ⟨l,r,hx,hb⟩:=k.ends
  have hf:=h.bed.fixed.other (h.bed.skeleton h.shell').1
  have hd:Continuous (fun δ:ℝ=>fderiv ℝ p.gap v (step δ)):=by unfold step;fun_prop
  have hz:0<fderiv ℝ p.gap v (step 0):=by simpa [step,B] using hj
  have ht:=((hd.continuousAt.eventually_const_lt hz).and (k.permits hf hx)).and (escape_near k.frame.well.mode)
  obtain ⟨δ,hδ,⟨he,ho⟩,ht⟩:=((show ∀ᶠ δ in 𝓝[>] (0:ℝ),0<δ from eventually_mem_nhdsWithin).and
    (ht.filter_mono nhdsWithin_le_nhds)).exists
  exact h.contradiction k hx hb hi (d:=step δ) rfl (neg_neg_of_pos hδ)
    (p.shifts k hs (by rw [one_mul];exact he)) ho ht
end Panel
end Chambers.Sct.Jump.Wire