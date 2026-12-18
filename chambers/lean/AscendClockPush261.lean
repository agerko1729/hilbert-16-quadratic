import AscendClockMap261

/-! First variation under any horizontal linear force,
using the same moving section as the pressure columns. -/
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Joint
open FourCycles
variable {m : Maps} {p : Params} {D : Point → ℝ} {u : Point}

def Maps.startForce (m : Maps) (p : Params) (v u : Point) :=
  wedge ((fit p u.2).field.eval (m.sec u)) (fderiv ℝ m.sec u v)

theorem Regular.force_reg (h : Regular m p D u) (v : Point) :
    DifferentiableAt ℝ (m.startForce p v) u := by
  have hc := h.chart.differentiableAt (by norm_num)
  have hf := (h.chart.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  unfold Maps.startForce wedge
  simp only [Params.field_eval,fit]
  fun_prop

theorem Regular.normal_reg (h : Regular m p D u) : DifferentiableAt ℝ (m.normal p) u :=
  (h.force_reg rad).neg

theorem Regular.press (h : Regular m p D u) (hz : D u=0) (v : Point) (b : Plane → ℝ)
    (hb : Continuous b) (hv : ∀ z, Regular.vector p v z=(b z,0)) :
    (∫ t in 0..m.time u, m.weight p u t*b (m.run u t)*((fit p u.2).field.eval (m.run u t)).2)=
      m.weight p u (m.time u)*m.normal p u*fderiv ℝ D u v-
      (m.weight p u (m.time u)-1)*m.startForce p v u := by
  let F := (fit p u.2).field
  let X := fun t => -(m.weight p u t*wedge (F.eval (m.run u t)) (m.column u v t))
  let G := fun t => m.weight p u t*b (m.run u t)*(F.eval (m.run u t)).2
  have hd (t : ℝ) (ht : t∈uIcc 0 (m.time u)) : HasDerivAt X (G t) t := by
    rw [uIcc_of_le h.period_pos.le] at ht
    have dc := h.columnD ht v
    rw [hv] at dc
    have hh := ((h.weightD ht).fun_mul (Retention.variation_rate F (h.solution ht) dc)).fun_neg
    apply hh.congr_deriv
    dsimp [G,F,wedge]
    ring
  have hc : ContinuousOn G (Icc 0 (m.time u)) := by
    intro t ht
    have hw := (h.weightD ht).continuousAt
    have hx := (h.solution ht).continuousAt
    apply ContinuousAt.continuousWithinAt
    unfold G Field.eval Poly.eval
    fun_prop
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hc.intervalIntegrable_of_Icc (μ:=volume) h.period_pos.le)
  change (∫ t in 0..m.time u,G t)=_
  rw [hh]
  have he : m.run u 0=m.sec u := h.start.self_of_nhds
  unfold X
  rw [h.terminal hz v,h.closed hz,Regular.weight_zero,h.initial,he]
  dsimp [Maps.startForce,Maps.normal,wedge,F]
  ring

end Chambers.Ascend.Joint