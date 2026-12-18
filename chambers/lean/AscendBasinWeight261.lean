import AscendBasinSafe261

/-! On the weak trace sheet the passive pressure column is
strictly positive also at negative index. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles Joint
variable {m : Maps} {p : Params} {D : Point → ℝ} {u : Point}
theorem weighted_unit (h : Regular m p D u) (hz : D u=0)
    (hh : Motion.col D rad u=0) : m.weight p u (m.time u)=1 := by
  have he := h.press hz rad (fun _ => 0) continuous_const (by intro z;simp [Regular.vector,rad])
  have hv : m.startForce p rad u= -m.normal p u := by simp [Maps.startForce,Maps.normal,Maps.tangent]
  unfold Motion.col at hh
  simp only [mul_zero,zero_mul,intervalIntegral.integral_zero,hh,hv] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show (m.weight p u (m.time u)-1)*m.normal p u=0 by
    linarith only [he])).resolve_right h.orientation.ne')


def power (p : Params) (y : ℝ) := Real.exp ((Real.log y-Real.log p.A)*(2*p.q))
def pressure (p : Params) (y : ℝ) := y*(power p y-1)/(2*p.q)
theorem pressure_D {y : ℝ} (h : Index p) (hy : 0<y) :
    HasDerivAt (pressure p) (1+(1+2*p.q)*pressure p y/y) y := by
  have hv := (((Real.hasDerivAt_log hy.ne').sub_const (Real.log p.A)).mul_const (2*p.q)).exp
  apply (((hasDerivAt_id' y).fun_mul (hv.sub_const 1)).div_const (2*p.q)).congr_deriv
  unfold pressure power
  generalize he : Real.exp _ = z
  have := h.ne
  field_simp;ring

theorem pressure_pos (h : Area p) {y : ℝ} (hy : 0<y) (hn : y≠p.A) : 0<p.h y*pressure p y := by
  have hr : 0<(y-p.A)*(Real.log y-Real.log p.A) := by
    rcases hn.lt_or_gt with hl|hl
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr hl) (sub_neg.mpr (Real.log_lt_log hy hl))
    exact mul_pos (sub_pos.mpr hl) (sub_pos.mpr (Real.log_lt_log h.pos hl))
  let z := (Real.log y-Real.log p.A)*(2*p.q)
  have he : 0<(Real.exp z-1)*z := by
    have hh : z≠0 := mul_ne_zero (right_ne_zero_of_mul hr.ne') (by have := h.ne;positivity)
    rcases hh.lt_or_gt with hz|hz
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr hz)) hz
    exact mul_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hz)) hz
  have hv : (p.h y*pressure p y)*z^2=(1+y)*((y-p.A)*(Real.log y-Real.log p.A))*((Real.exp z-1)*z) := by
    unfold pressure power Params.h z
    generalize Real.exp _=x
    have := h.ne
    field_simp
  exact pos_of_mul_pos_left (hv.symm ▸ mul_pos (mul_pos (add_pos zero_lt_one hy) hr) he) (sq_nonneg _)

theorem trace_split (h : Index p) (z : Plane) (hy : 0<z.2) :
    p.field.trace z=p.h z.2+(1+2*p.q)*(p.field.eval z).2/z.2 := by
  have := h.bank
  simp only [Params.h,Params.field,Field.trace,Field.eval,Poly.eval,Poly.dx,Poly.dy]
  field_simp;ring

def liftPressure (m : Maps) (p : Params) (u : Point) (t : ℝ) :=
  -(m.weight p u t*wedge (p.field.eval (m.run u t)) (m.column u bias t))-
   m.weight p u t*pressure p (m.run u t).2

theorem lift_D (h : Joint.Regular m p D u) (hp : Index p) (hu : u.2=base p)
    {t : ℝ} (ht : t∈Icc 0 (m.time u)) :
    HasDerivAt (liftPressure m p u) (m.weight p u t*(p.h (m.run u t).2*pressure p (m.run u t).2)) t := by
  have hv (z : Plane) : Joint.Regular.vector p bias z=(1,0) := by simp [Joint.Regular.vector,bias]
  have he := h.columnD ht bias
  have hs := h.solution ht
  have hw := h.weightD ht
  rw [hu,original] at he hs hw
  rw [hv] at he
  have ha := (hw.fun_mul (Retention.variation_rate p.field hs he)).fun_neg
  have hb := hw.fun_mul ((pressure_D hp (h.upper t ht)).comp t hs.snd)
  apply (ha.fun_sub hb).congr_deriv
  rw [trace_split hp _ (h.upper t ht)]
  dsimp [wedge]
  ring

end Chambers.Ascend.Basin
