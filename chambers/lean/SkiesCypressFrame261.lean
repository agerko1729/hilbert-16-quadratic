import SkiesYewPressure261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Cypress
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.Variation (κ b₀)
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight)
open Ascend.Joint
open Ascend.Motion (col)
open Bautin.Sky.Press (V)
open FourCycles
open Yew (pull mass)
variable {m:Maps} {p:Params} {D:Point→ℝ} {u:Point} {x y d e:ℝ}

variable {t:ℝ}

def frame (m:Maps) (p:Params) (u:Point) (t:ℝ):= -wedge ((fit p u.2).field.eval (m.run u t)) (m.column u rad t)
def normW (m:Maps) (p:Params) (u:Point) (t:ℝ):=m.normal p u/frame m p u t
theorem conserved (h:Regular m p D u) (ht:t∈Icc 0 (m.time u)):
    m.weight p u t*frame m p u t=m.normal p u:=by
  let F:=(fit p u.2).field
  let H:=fun t=>m.weight p u t*frame m p u t
  have hd(s)(hs:s∈Icc 0 (m.time u)):HasDerivAt H 0 s:=by
    have dc:=h.columnD hs rad
    have he:Regular.vector p rad (m.run u s)=(0,0):=by simp [Regular.vector,rad]
    rw [he] at dc
    apply ((h.weightD hs).fun_mul (Retention.variation_rate F (h.solution hs) dc).fun_neg).congr_deriv
    dsimp [F,wedge];ring
  have hv:‖H t-H 0‖≤0*‖t-0‖:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs=>(hd s hs).hasDerivWithinAt) (by simp) (convex_Icc _ _) (left_mem_Icc.mpr h.period_pos.le) ht
  have he:H t=H 0:=sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hv))
  change H t=_
  rw [he];unfold H frame
  rw [Regular.weight_zero,h.initial,show m.run u 0=m.sec u from h.start.self_of_nhds,one_mul];rfl
theorem frame_pos (h:Regular m p D u) (ht:t∈Icc 0 (m.time u)):0<frame m p u t:=
  pos_of_mul_pos_right ((conserved h ht).trans_gt h.orientation) (Real.exp_pos _).le
theorem value (h:Regular m p D u) (ht:t∈Icc 0 (m.time u)):normW m p u t=m.weight p u t:=
  (div_eq_iff (frame_pos h ht).ne').mpr (conserved h ht).symm
theorem regular_fit (h:Regular m p D u):Regular m (fit p u.2) D u:=
  ⟨h.period_pos,h.chart,h.dtime,h.ddisp,h.start,h.returns,h.orientation,h.upper,h.smooth,h.ode⟩
theorem W_ct (h:Regular m p D u) (ht:t∈Icc 0 (m.time u)):
    ContinuousAt (fun z:ℝ×Point=>normW m p z.2 z.1) (t,u):=by
  have hN:ContinuousAt (fun z:ℝ×Point=>m.normal p z.2) (t,u):=
    h.normal_reg.continuousAt.comp_of_eq (continuousAt_snd (p:=(t,u))) rfl
  have hv:ContinuousAt (fderiv ℝ m.z) (t,u):=(show ContDiffAt ℝ 1 _ _ from (h.smooth _ ht).fderiv_right (by norm_num)).continuousAt
  have hh:ContinuousAt (fun z:ℝ×Point=>m.column z.2 rad z.1) (t,u):=hv.clm_apply continuousAt_const
  have hz:ContinuousAt (fun z:ℝ×Point=>m.run z.2 z.1) (t,u):=(h.smooth _ ht).continuousAt
  apply hN.div _ (frame_pos h ht).ne'
  simp only [frame,wedge,Field.eval,Params.field,Poly.eval,fit,div_eq_mul_inv];fun_prop
end Chambers.Skies.Median.Haven.Cypress