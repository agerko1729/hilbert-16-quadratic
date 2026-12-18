import StrandNormal261

/-! The unstable branch in affine coordinates
    is analytic in the field, the saddle and the
    linearizing coordinate. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Strand
open Chambers.Affine

abbrev Trace := Site × ℝ
def tangent (W:Trace→Plane) (z:Trace):=fderiv ℝ W z (0,1)
theorem tangent_at {W:Trace→Plane} {z:Trace} (h:AnalyticAt ℝ W z) :
    AnalyticAt ℝ (tangent W) z:=(h.fderiv.contDiffAt.clm_apply contDiffAt_const).analyticAt
theorem tangent_deriv {W:Trace→Plane} {z:Trace} (h:DifferentiableAt ℝ W z) :
    HasDerivAt (fun s:ℝ=>W (z.1,s)) (tangent W z) z.2:=
  h.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2))
structure Thread (u:Site) where
  good:Good (mat u)
  W:Trace→Plane
  analytic:AnalyticAt ℝ W (u,0)
  start:∀v,W (v,0)=v.2
  base:tangent W (u,0)=(A u).1
  ode:∀ᶠ z in 𝓝 (u,0),vel z.1.1 z.1.2=0 → (spur z.1*z.2) • tangent W z=vel z.1.1 (W z)
theorem actD {g:ℝ→Plane} {d:Plane} {s:ℝ} (M:Matrix2) (h:HasDerivAt g d s):
    HasDerivAt (fun t=>act M (g t)) (act M d) s:=by
  have hx:HasDerivAt (fun t=>(g t).1) d.1 s:=h.fst
  have hy:HasDerivAt (fun t=>(g t).2) d.2 s:=h.snd
  exact ((hx.const_mul M.1.1).add (hy.const_mul M.2.1)).prodMk
    ((hx.const_mul M.1.2).add (hy.const_mul M.2.2))
variable {u:Site}
theorem thread (h:Good (mat u)) : Nonempty (Thread u):=by
  obtain ⟨g,hg,hg',hd⟩:=branch h.ratio
  let U (z:Trace):=(normField z.1,z.2)
  let W (z:Trace):=z.1.2+act (A z.1) (g (U z))
  have hu:AnalyticAt ℝ U (u,0):= (h.at_normal.comp (x:=(u,(0:ℝ))) analyticAt_fst).prod analyticAt_snd
  have hw:AnalyticAt ℝ W (u,0):=by
    have hG:ContDiffAt ℝ ω (g ∘ U) (u,0):=(hg.comp (f:=U) (x:=(u,0)) hu).contDiffAt
    have hA:=h.at_A.contDiffAt (n:=ω)
    apply ContDiffAt.analyticAt
    change ContDiffAt ℝ ω (fun z:Trace=>z.1.2+act (A z.1) ((g ∘ U) z)) (u,0)
    have hc:ContDiff ℝ ω (fun z:Matrix2×Plane=>act z.1 z.2):=by unfold act;fun_prop
    have hU:ContDiffAt ℝ ω (fun z:Trace=>A z.1) (u,0):=hA.comp (f:=Prod.fst) (u,(0:ℝ)) contDiffAt_fst
    exact contDiffAt_fst.snd.add (hc.contDiffAt.comp _ (hU.prodMk hG))
  have hh:∀ᶠ z in 𝓝 (u,0),(z.2=0 → tangent W z=(A z.1).1) ∧
      (vel z.1.1 z.1.2=0 → (spur z.1*z.2) • tangent W z=vel z.1.1 (W z)):=by
    filter_upwards [hw.eventually_analyticAt,hu.continuousAt.eventually hd,
        continuousAt_fst.eventually (mat_smooth.continuous.continuousAt.eventually h.near)] with z hw hd hh
    obtain ⟨d,hd,h₀,he⟩:=hd
    have ht:HasDerivAt (fun t=> W (z.1,t)) (act (A z.1) d) z.2:=(actD (A z.1) hd).const_add z.1.2
    have hv: tangent W z=act (A z.1) d:=(tangent_deriv hw.differentiableAt).unique ht
    rw [hv]
    refine ⟨fun hz=>?_,fun hs=>?_⟩
    · rw [h₀ hz];simp [act]
    change z.2 • d=flow (normField z.1) (g (U z)) at he
    rw [mul_smul,←act_scale (A z.1) d z.2,he]
    exact hh.conjugate _ hs
  exact ⟨⟨h,W,hw,by simp [W,U,hg',act_zero],hh.self_of_nhds.1 rfl,hh.mono fun _ h=>h.2⟩⟩
end Chambers.Strand
