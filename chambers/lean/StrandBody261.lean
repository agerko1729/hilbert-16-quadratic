import StrandBoot261
import Four261
import FourCycles.FlowAlong

/-! Extend the initial analytic branch
    uniformly to an open interval covering
    the rest of the incoming segment. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Strand
open Chambers.Affine

open FourCycles
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {v:E} {z:ℝ→Plane} {K:E→Site}
def encode (f:Coeff):=Flow.coefficients (field f)
theorem smooth_code:ContDiff ℝ ω encode:=by
  apply contDiff_pi.mpr
  intro j
  fin_cases j <;> simp [encode,Flow.coefficients,field] <;>fun_prop

structure Body (k:Boot K v z) where
  δ:ℝ
  pos:0<δ
  g:E×ℝ→Plane
  solve:∀ᶠ w in 𝓝 v,g (w,k.a)=k.g (w,k.a) ∧ ∀ t,k.a≤t → t<δ → Sound K g w t
  same:∀ t∈Icc k.a 0,g (v,t)=z t

omit [CompleteSpace E] in
theorem Boot.body (k:Boot K v z) (h:ToSaddle K v z):Nonempty (Body k):=by
  let a:=k.a
  have ha:a< -2:=k.neg
  let y(t:ℝ):=z (t+a)
  let D(w:E):Flow.Data:=(encode (K w).1,k.g (w,a))
  let G(w:E×ℝ):=(D w.1,w.2-a)
  have hd:D v=(encode (K v).1,y 0):=by simp [D,y,k.same a (le_add_of_nonneg_right zero_le_one)]
  have hk:AnalyticAt ℝ D v:=by
    have he:ContDiffAt ℝ ω (fun w:E=> (w,a)) v:=by fun_prop
    have hi:ContDiffAt ℝ ω k.g (v,a):=(k.solve.self_of_nhds a (le_add_of_nonneg_right zero_le_one)).1.contDiffAt
    exact ((smooth_code.contDiffAt.comp _ h.analytic.contDiffAt.fst).prodMk
      (hi.comp (f:=fun w:E=>(w,a)) v he)).analyticAt
  have ho(t:ℝ):HasDerivAt y ((Flow.field (encode (K v).1)).eval (y t)) t:=by
    simpa only [y,one_smul,encode,Flow.field_coefficients,field_eval,comp_def] using
      (h.ode (t+a)).scomp t ((hasDerivAt_id' t).add_const a)
  obtain ⟨f,V,hV,δ,hδ,he,hf⟩:=Flow.analytic_along (encode (K v).1) (show 0≤-a by linarith) (fun t _=>ho t)
  let g:=f ∘ G
  refine ⟨⟨δ,hδ,g,?_,?_⟩⟩
  · rw [←hd] at hV
    filter_upwards [hk.continuousAt.eventually_mem hV,hk.eventually_analyticAt] with w hw hk
    have hj:=hf _ hw
    refine ⟨?_,fun t ht ht'=>?_⟩
    · change f (D w,a-a)=_
      rw [sub_self,hj.1]
    have hh:=hj.2 (t-a) ⟨by linarith,by linarith⟩
    have hp:AnalyticAt ℝ G (w,t):=by
      have h₀:ContDiffAt ℝ ω (fun x:E×ℝ=>D x.1) (w,t):=hk.contDiffAt.comp (f:=Prod.fst) (w,t) contDiffAt_fst
      exact (h₀.prodMk (contDiffAt_snd.sub contDiffAt_const)).analyticAt
    refine ⟨hh.1.comp (f:=G) (x:=(w,t)) hp,?_⟩
    have hh:=hh.2.scomp t ((hasDerivAt_id' t).sub_const a)
    simpa only [g,G,D,one_smul,encode,Flow.field_coefficients,field_eval,comp_def] using hh
  intro t ht
  change f (D v,t-a)=z t
  rw [hd,he _ ⟨sub_nonneg.mpr ht.1,by linarith [ht.2]⟩]
  simp [y,a]
end Chambers.Strand
