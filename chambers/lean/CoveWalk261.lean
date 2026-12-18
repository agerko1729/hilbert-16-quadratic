import CoveAnalytic261

/-! Realize the prescribed affine pressure
    by a tangent direction on the simultaneous locus. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Cove
open FourCycles
variable {v:Site} {m:Plane} {p:Params} {z:ℝ}
open ChamberAffineAct (Kr)
variable {b:Plane}
namespace Square
variable (h:Square b)
include h
theorem growth:0<fderiv ℝ K b (0,1):=by
  have hj:HasDerivAt (fun t:ℝ=>(b.1,t)) (0,1) b.2:=(hasDerivAt_const ..).prodMk (hasDerivAt_id' _)
  have he:HasDerivAt (fun t:ℝ=>X (b.1,t)) ((D b-b.1)/(1-b.2)^2) b.2:=by
    have hc:=hasDerivAt_id' b.2
    refine (((hc.const_mul b.1).const_sub (D b)).fun_div (hc.const_sub 1) (sub_pos.mpr h.2.2).ne').congr_deriv ?_
    ring
  have hk:= (h.smooth.analyticAt.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq b.2 hj rfl).unique
    ((((hasDerivAt_id' b.2).fun_pow 2).const_mul b.1).fun_mul he)
  rw [hk]
  have hp:=h.1.1
  have hy:=h.2.1
  have hh:=sub_pos.mpr h.2.2
  have hv:=sub_pos.mpr h.tall
  have hg:=h.pos
  positivity
end Square
def target (b:Plane):=Kr b.1 (K b)
def dir (b:Plane):Plane:=(1,(target b-fderiv ℝ K b (1,0))/fderiv ℝ K b (0,1))
def step (b:Plane) (t:ℝ):=b+t • dir b
def walk (b:Plane):=map ∘ step b
def tangent (b:Plane):=fderiv ℝ map b (dir b)
@[simp] theorem begin_step (b:Plane):step b 0=b:=by simp [step]
@[simp] theorem begin_walk (b:Plane):walk b 0=map b:=by simp [walk]
theorem stepping (b:Plane):AnalyticAt ℝ (step b) 0:=by
  apply ContDiffAt.analyticAt;unfold step;fun_prop
theorem heading (b:Plane):HasDerivAt (step b) (dir b) 0:=by
  unfold step
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (dir b)).const_add b
namespace Square
variable (h:Square b)
include h
theorem k_deriv:HasDerivAt (K ∘ step b) (target b) 0:=by
  refine (h.smooth.analyticAt.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (heading b) (begin_step _).symm).congr_deriv ?_
  rw [show dir b=(1,0)+(dir b).2 • (0,1) by simp [dir],map_add,map_smul,smul_eq_mul]
  unfold dir;dsimp only
  rw [div_mul_cancel₀ _ h.growth.ne'];ring
theorem walk_deriv:HasDerivAt (walk b) (tangent b) 0:=
  h.plan_smooth.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (heading b) (begin_step _).symm
theorem regular_walk:AnalyticAt ℝ (walk b) 0:=by
  have hm:AnalyticAt ℝ map (step b 0):=by rw [begin_step];exact h.plan_smooth
  exact hm.comp (stepping b)
end Square
end Chambers.Sct.Jump.Shoal.Cove
