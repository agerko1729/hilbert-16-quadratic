import StrandPanel261
import CrestStep261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Wire.Flex
open FourCycles
open ChamberTimeIntegral (Column)
open ChamberEndpointVariation (Family move outer Splits)
variable {v:Site} {c:Knot v} {j:ℝ} {a:Site→Plane}
theorem Freg (h:0<1+2*v.1.1):AnalyticAt ℝ F v:=by
  have hq:1+2*v.1.1≠0:=h.ne'
  apply ContDiffAt.analyticAt
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;>simp [F,Bautin.model,decode] <;>fun_prop (disch:=assumption)
structure Info (v:Site) (a:Site→Plane) (c:Knot v):Prop where
  bank:0<1+2*v.1.1
  smooth:AnalyticAt ℝ a v
  solve:∀ᶠ w in 𝓝 v,Crest w (a w)
  high:(decode v).A+c.h=(a v).2
variable (h:Info v a c)
include h
theorem Info.positive:0<(a v).2:=by rw [←h.high];exact add_pos (c.bottom.trans c.positive) c.top
theorem Info.shape:a v=((decode v).xNull (a v).2,(a v).2):=
  Params.nullcline_of_mark h.positive ((Ascend.evalu ..).trans h.solve.self_of_nhds.eval)

theorem Info.good (hj:j^2=1):Strand.Good (Strand.mat (chart a j v)):=by
  have hx:=h.solve.self_of_nhds
  have hy:0<(a v).2:=h.positive
  have hn:j≠0:=by intro e;norm_num [e] at hj
  constructor
  · change Affine.determinant (Affine.jac (j • F v) (a v))<0
    rw [Affine.determinant_jac,smul_det,hj,one_mul]
    exact hx.neg
  simpa [Strand.mat,chart,Affine.jac,F,Bautin.model] using mul_ne_zero hn hy.ne'
theorem Info.terminal (hj:j^2=1):Tendsto (ride c j) atBot (𝓝 (a v)):=by
  have hd: (-j)^2=1:=by rwa [neg_sq]
  have hk:((decode v).xNull ((decode v).A+c.h),(decode v).A+c.h)=a v:=by
    rw [h.high];exact h.shape.symm
  unfold ride
  simpa only [comp_def,neg_mul_neg,hk] using (c.stop (-j) hd).comp tendsto_neg_atBot_atTop

theorem Info.way (hj:j^2=1):Nonempty (Way a c j):=by
  have hu:Strand.ToSaddle (chart a j) v (ride c j):=by
    have ha:=Freg h.bank
    have h₀: AnalyticAt ℝ (fun _ : Site=>j) v:=analyticAt_const
    refine ⟨(h₀.smul ha).prod h.smooth,?_,h.good hj,?_,h.terminal hj⟩
    · filter_upwards [h.solve] with w hw
      change vel (j • F w) (a w)=0
      rw [scaled,show (decode w).field.eval (a w)=0 from (Ascend.evalu ..).trans hw.eval,smul_zero]
    intro t
    have hd:HasDerivAt (fun t:ℝ=>j*t) j t:=by simpa using (hasDerivAt_id' t).const_mul j
    change HasDerivAt _ (vel (j • F v) (c.z (j*t))) t
    rw [scaled]
    exact (c.ode (j*t)).scomp t hd
  apply hu.slice
  have hn:j≠0:=by intro e;norm_num [e] at hj
  have hz:0<(decode v).A-c.M:=sub_pos.mpr c.positive
  change (vel (j • F v) (c.z (j*0))).1≠0
  rw [mul_zero,scaled,c.turn,Params.field_nullcline _ hz.ne']
  exact mul_ne_zero hn (ChamberLoopGeometry.bottom c).ne'

end Chambers.Sct.Jump.Wire.Flex