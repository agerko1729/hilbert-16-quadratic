import StrandThread261

/-! Express the saddle branch as a graph
    over height relative to the saddle. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Strand
open Chambers.Affine

variable {u:Site}
namespace Thread
variable (T:Thread u)
structure Chart where
  i:Trace→ℝ
  analytic:AnalyticAt ℝ i (u,0)
  base:i (u,0)=0
  right:∀ᶠ z in 𝓝 (u,0),(T.W (z.1,i z)).2=z.1.2.2+z.2
  left:∀ᶠ z in 𝓝 (u,0),i (z.1,(T.W z).2-z.1.2.2)=z.2

theorem chart : Nonempty T.Chart:=by
  let H (z:Trace×ℝ):=(T.W (z.1.1,z.2)).2-(z.1.1.2.2+z.1.2)
  have hs : ContDiffAt ℝ ω H ((u,0),0):=by
    have hi : ContDiffAt ℝ ω (fun z:Trace×ℝ=>(z.1.1,z.2)) ((u,0),0):=by fun_prop
    exact (T.analytic.contDiffAt.comp (f:=fun z:Trace×ℝ=>(z.1.1,z.2)) ((u,0),0) hi).snd.sub (contDiffAt_fst.fst.snd.snd.add contDiffAt_fst.snd)
  have h₀:H ((u,0),0)=0:=by simp [H,T.start]
  have hn:(ω : WithTop ℕ∞)≠0:=by simp
  have hf:(fderiv ℝ H ((u,0),0) ∘L .inr ℝ Trace ℝ).IsInvertible:=by
    have hk:HasDerivAt (fun t:ℝ=>((u,(0:ℝ)),t)) (0,1) 0:=
      (hasDerivAt_const 0 (u,(0:ℝ))).prodMk (hasDerivAt_id' (0:ℝ))
    have hd:HasDerivAt (fun t:ℝ=>H ((u,0),t)) 1 0:=by
      have hh:=tangent_deriv T.analytic.differentiableAt
      rw [T.base] at hh
      have hv: HasDerivAt (fun t:ℝ=>(T.W (u,t)).2) 1 0:=hh.snd
      exact hv.sub_const (u.2.2+0)
    have he:=((hs.differentiableAt hn).hasFDerivAt.comp_hasDerivAt 0 hk).unique hd
    refine ⟨.refl ℝ ℝ,?_⟩
    ext
    simpa using he.symm
  let i:=hs.implicitFunction hn hf
  refine ⟨⟨i,(hs.contDiffAt_implicitFunction hn hf).analyticAt,hs.implicitFunction_apply_self hn hf,?_,?_⟩⟩
  · filter_upwards [hs.eventually_apply_implicitFunction hn hf] with z hz
    exact sub_eq_zero.mp (hz.trans h₀)
  have ht:Tendsto (fun z:Trace=>((z.1,(T.W z).2-z.1.2.2),z.2)) (𝓝 (u,0)) (𝓝 ((u,0),0)):=by
    have hh:ContinuousAt (fun z:Trace=>((z.1,(T.W z).2-z.1.2.2),z.2)) (u,0):=
      (continuousAt_fst.prodMk (T.analytic.continuousAt.snd.sub continuousAt_fst.snd.snd)).prodMk continuousAt_snd
    simpa [T.start] using hh.tendsto
  filter_upwards [ht.eventually (hs.eventually_apply_eq_iff_implicitFunction hn hf)] with z hz
  apply hz.mp
  simp [H,T.start]
end Thread
end Chambers.Strand
