import SkiesYewSlack261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Yew
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.Variation (κ b₀)
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight)
open Ascend.Joint
open Ascend.Motion (col)
variable {m:Maps} {p:Params} {D:Point→ℝ} {u:Point} {A B y:ℝ}

open Bautin.Sky (off dip g)
open Bautin.Sky.Pull (Rm Qy Q_D)
open Dune.Course (Lift)
variable {v:Flight p} {d e:ℝ}
theorem weight (v:Flight p) (hy:0<y):
    speed v y+y*Qy p (v.tangent y) y+Rm p (v.tangent y) y=factor v y*y*speed v y:=by
  have hu:speed v y≠0:=(v.run_pos hy).ne'
  have hg:(1+2*p.q)*g p=p.A:=mul_div_cancel₀ _ (show 1+2*p.q≠0 by linarith only [v.good.positive])
  unfold factor;field_simp
  simp only [speed,Flight.run,Qy,Rm,Params.k]
  linear_combination -hg
namespace Slack
variable (h:Slack v d e)
def bend (y:ℝ):= -h.b y/(y*speed v y)
def amount (y:ℝ):=h.f y-factor v y*h.b y
def shift (y:ℝ):=(h.bend y*(Rm p (v.tangent y) y-v.ratioTerm y*y^2)-h.amount y)/speed v y
theorem slope (hy:0<y):HasDerivAt h.bend (h.shift y/y) y:=by
  have hj:=Q_D (v.tangent_rate hy) p
  have hh:HasDerivAt (speed v) (y^2*(v.ratioTerm y/y)+Qy p (v.tangent y) y) y:=hj
  have hq:0<speed v y:=v.run_pos hy
  apply ((h.smooth y hy).neg.fun_div ((hasDerivAt_id' y).fun_mul hh) (mul_pos hy hq).ne').congr_deriv
  unfold shift bend amount
  dsimp;field_simp
  linear_combination h.b y*(weight v hy)
theorem quiet (hy:y∉Ioo h.s h.t):h.bend y=0∧h.shift y=0:=by
  simp [bend,shift,amount,(h.off _ hy).1,(h.off _ hy).2]
theorem calm (hy:0<y):ContinuousAt h.shift y:=by
  have hB:ContinuousAt h.bend y:=(h.slope hy).continuousAt
  have hC:=velocity v hy
  have hq:0<speed v y:=v.run_pos hy
  have hu:ContinuousAt h.amount y:=(h.ct y hy).sub ((regular (d:=d) (e:=e) v hy).1.mul (h.smooth y hy).continuousAt)
  have hf:ContinuousAt v.tangent y:=(v.tangent_rate hy).continuousAt
  have hg:=v.ratioTerm_cont hy
  unfold shift Rm;fun_prop (disch:=positivity)
def addend:Lift v where
  f:=h.bend
  g:=h.shift
  slope _ hy:=h.slope hy
  bounded:=by
    let F:=fun y=>max |(1+y)*h.bend y| |(1+y)*h.shift y|
    have hc:ContinuousOn F (Icc h.s h.t):=by
      intro y hy
      have ht:=h.left.trans_le hy.1
      have he:ContinuousAt h.bend y:=(h.slope ht).continuousAt
      have hg:=h.calm ht
      unfold F;apply ContinuousAt.continuousWithinAt;fun_prop
    obtain ⟨M,hM⟩:=isCompact_Icc.bddAbove_image hc
    refine ⟨max M 0,fun y _=>?_⟩
    by_cases e:y∈Ioo h.s h.t
    · exact max_le_iff.mp ((hM ⟨_,Ioo_subset_Icc_self e,rfl⟩).trans (le_max_left _ _))
    simp [(h.quiet e).1,(h.quiet e).2]
theorem bill (hy:0<y):
    h.bend y*(Rm p (v.tangent y) y-v.ratioTerm y*y^2)-h.shift y*speed v y=
      h.f y-factor v y*h.b y:=by
  unfold shift amount
  rw [div_mul_cancel₀ _ (show speed v y≠0 from (v.run_pos hy).ne')];ring
end Slack
end Chambers.Skies.Median.Haven.Yew