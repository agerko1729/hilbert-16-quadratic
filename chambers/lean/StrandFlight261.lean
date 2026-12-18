import StrandClock261
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Linearized flight at large negative time is
    uniform under small changes of the field
    and marked equilibrium. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Strand
open Chambers.Affine

namespace Thread
variable {u:Site} (T:Thread u)
def run (x:ℝ) (w:Trace):Trace:=(w.1,pace w.1 x w.2)
theorem drift (x:ℝ) (h:Good (mat u)) : Tendsto (run x) (𝓝 u ×ˢ atBot) (𝓝 (u,0)):=by
  have hm:Tendsto (fun w:Trace=>spur w.1) (𝓝 u ×ˢ atBot) (𝓝 (spur u)):=
    h.at_spur.continuousAt.tendsto.comp tendsto_fst
  have hh:Tendsto (fun w:Trace=>spur w.1*w.2) (𝓝 u ×ˢ atBot) atBot:=hm.pos_mul_atBot h.above tendsto_snd
  have hi:Tendsto (fun w:Trace=>pace w.1 x w.2) (𝓝 u ×ˢ atBot) (𝓝 0):=by
    simpa only [pace,comp_apply,mul_zero] using (Real.tendsto_exp_atBot.comp hh).const_mul x
  exact tendsto_fst.prodMk_nhds hi

theorem paceD (x t:ℝ):HasDerivAt (pace u x) (spur u*pace u x t) t:=by
  apply ((((hasDerivAt_id' t).const_mul (spur u)).exp).const_mul x).congr_deriv
  unfold pace;ring
theorem analytic_run (x:ℝ) {w:Trace} (h:AnalyticAt ℝ spur w.1):AnalyticAt ℝ (run x) w:=by
  have ha:ContDiffAt ℝ ω (fun z:Trace=>spur z.1) w:=h.contDiffAt.comp (f:=Prod.fst) w contDiffAt_fst
  exact (contDiffAt_fst.prodMk (contDiffAt_const.mul (ha.mul contDiffAt_snd).exp)).analyticAt
def Test (x:ℝ) (w:Trace):=AnalyticAt ℝ (T.play x) w ∧
    (vel w.1.1 w.1.2=0 → HasDerivAt (fun t=>T.play x (w.1,t)) (vel w.1.1 (T.play x w)) w.2)
theorem flight (x:ℝ):∀ᶠ w:Trace in 𝓝 u ×ˢ atBot,T.Test x w:=by
  have hr:=drift x T.good
  have ht:Tendsto (Prod.fst:Trace→Site) (𝓝 u ×ˢ atBot) (𝓝 u):=tendsto_fst
  filter_upwards [ht.eventually T.good.at_spur.eventually_analyticAt,hr.eventually T.ode,
    hr.eventually T.analytic.eventually_analyticAt] with w hp ho ha
  refine ⟨ha.comp (analytic_run x hp),fun hv=>?_⟩
  have hz:HasDerivAt (fun t=>T.W (w.1,t)) (tangent T.W (run x w)) (pace w.1 x w.2):=
    tangent_deriv ha.differentiableAt
  have hh:=hz.scomp w.2 (paceD (u:=w.1) x w.2)
  exact hh.congr_deriv (ho hv)
theorem rest (x:ℝ):Tendsto (T.play x) (𝓝 u ×ˢ atBot) (𝓝 u.2):=by
  have he:=T.analytic.continuousAt.tendsto.comp (drift x T.good)
  rw [T.start] at he
  exact he
end Thread
end Chambers.Strand
