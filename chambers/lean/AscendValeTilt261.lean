import AscendValeRates261
import AscendBasinPush261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}

open FourCycles Joint
variable {m : Maps} {D : Point → ℝ} {u : Point}
def power (p : Params) (y : ℝ) := Real.exp ((Real.log y-Real.log p.A)*(2*p.q-1))
def pressure (p : Params) (y : ℝ) := y^2*(power p y-1)/(2*p.q-1)
theorem pressure_D {y : ℝ} (h : Index p) (hy : 0<y) :
    HasDerivAt (pressure p) (y+(1+2*p.q)*pressure p y/y) y := by
  have hv := (((Real.hasDerivAt_log hy.ne').sub_const (Real.log p.A)).mul_const (2*p.q-1)).exp
  apply ((((hasDerivAt_id' y).pow 2).fun_mul (hv.sub_const 1)).div_const (2*p.q-1)).congr_deriv
  unfold pressure power
  generalize he : Real.exp _ = z
  have := show 2*p.q-1≠0 by linarith only [h.high]
  simp only [Pi.pow_apply]
  field_simp;ring

theorem pressure_pos (h : Area p) {y : ℝ} (hy : 0<y) (hn : y≠p.A) : 0<p.h y*pressure p y := by
  have hr : 0<(y-p.A)*(Real.log y-Real.log p.A) := by
    rcases hn.lt_or_gt with hl|hl
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr hl) (sub_neg.mpr (Real.log_lt_log hy hl))
    exact mul_pos (sub_pos.mpr hl) (sub_pos.mpr (Real.log_lt_log h.pos hl))
  let z := (Real.log y-Real.log p.A)*(2*p.q-1)
  have he : 0<(Real.exp z-1)*z := by
    have hh : z≠0 := mul_ne_zero (right_ne_zero_of_mul hr.ne') (by linarith only [h.high])
    rcases hh.lt_or_gt with hz|hz
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr hz)) hz
    exact mul_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hz)) hz
  have hv : (p.h y*pressure p y)*z^2=y*(1+y)*((y-p.A)*(Real.log y-Real.log p.A))*((Real.exp z-1)*z) := by
    unfold pressure power Params.h z
    generalize Real.exp _=x
    have := show 2*p.q-1≠0 by linarith only [h.high]
    field_simp
  exact pos_of_mul_pos_left (hv.symm ▸ mul_pos (mul_pos (mul_pos hy (add_pos zero_lt_one hy)) hr) he) (sq_nonneg _)

def liftPressure (m : Maps) (p : Params) (u : Point) (t : ℝ) :=
  -(m.weight p u t*wedge (p.field.eval (m.run u t)) (m.column u shear t))-
   m.weight p u t*pressure p (m.run u t).2

theorem lift_D (h : Joint.Regular m p D u) (hp : Index p) (hu : u.2=base p)
    {t : ℝ} (ht : t∈Icc 0 (m.time u)) :
    HasDerivAt (liftPressure m p u) (m.weight p u t*(p.h (m.run u t).2*pressure p (m.run u t).2)) t := by
  have hv (z : Plane) : Joint.Regular.vector p shear z=(z.2,0) := by simp [Joint.Regular.vector,shear]
  have he := h.columnD ht shear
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

private theorem rate_zero {s : Set ℝ} {f : ℝ → ℝ} {b x d : ℝ}
    (he : EqOn f (fun _ => b) s) (hc : UniqueDiffOn ℝ s) (hx : x∈s) (hd : HasDerivAt f d x) : d=0 := by
  have hb : HasDerivWithinAt f 0 s x := (hasDerivWithinAt_const x s b).congr he (he hx)
  exact (hd.hasDerivWithinAt.derivWithin (hc x hx)).symm.trans (hb.derivWithin (hc x hx))

theorem pressure_gain (h : Joint.Regular m p D u) (hp : Mark p) (hu : u.2=base p) :
    liftPressure m p u 0 < liftPressure m p u (m.time u) := by
  let f := liftPressure m p u
  let T := m.time u
  have ht : 0<T := h.period_pos
  have h₀ : (0:ℝ)∈Icc 0 T := ⟨le_rfl,ht.le⟩
  have hT : T∈Icc 0 T := ⟨ht.le,le_rfl⟩
  have hd (t : ℝ) (ht : t∈Icc 0 T) := lift_D h hp.toArea.toIndex hu ht
  have hm : MonotoneOn f (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    intro t ht
    have hb := interior_subset ht
    rw [(hd t hb).deriv]
    by_cases he : (m.run u t).2=p.A
    · rw [he];simp [Params.h]
    exact (mul_pos (Real.exp_pos _) (pressure_pos hp.toArea (h.upper t hb) he)).le
  by_contra! hn
  have hc : EqOn f (fun _ => f 0) (Icc 0 T) := fun _ ht =>
    le_antisymm ((hm ht hT ht.2).trans hn) (hm h₀ ht ht.1)
  have hy : EqOn (fun t => (m.run u t).2) (fun _ => p.A) (Icc 0 T) := by
    intro t hz
    by_contra he
    have hx := rate_zero hc (uniqueDiffOn_Icc ht) hz (hd t hz)
    exact (mul_pos (Real.exp_pos _) (pressure_pos hp.toArea (h.upper t hz) he)).ne' hx
  have hv := rate_zero hy (uniqueDiffOn_Icc ht) h₀ (h.solution h₀).snd
  have hz : m.run u 0=m.sec u := h.start.self_of_nhds
  have hw : (m.sec u).2=p.A := hz ▸ hy h₀
  rw [hu,original,hz,p.field_eval] at hv
  change (m.sec u).1*(m.sec u).2+p.A/(1+2*p.q)=0 at hv
  rw [hw,div_eq_mul_inv] at hv
  have hx : (m.sec u).1= -p.t := by
    apply mul_right_cancel₀ hp.toArea.pos.ne'
    unfold Params.t
    linarith only [hv]
  have he : m.sec u=vertex p := Prod.ext hx hw
  have hh := h.orientation
  rw [Maps.normal,hu,original,he,hp.zero] at hh
  simp [wedge] at hh

theorem strict_shear (h : Joint.Regular m p D u) (hp : Mark p) (hu : u.2=base p)
    (hz : D u=0) (hr : Motion.col D rad u=0) : 0<Motion.col D shear u := by
  have he := pressure_gain h hp hu
  have h₀ : m.run u 0=m.sec u := h.start.self_of_nhds
  simp only [liftPressure,h.terminal hz shear,h.closed hz,Joint.Regular.weight_zero,
    weighted_unit h hz hr,h₀,one_mul,hu,original] at he
  have hv : 0<Motion.col D shear u*m.normal p u := by
    unfold Motion.col Maps.normal
    rw [hu,original]
    unfold wedge at he ⊢
    dsimp at he ⊢
    linarith only [he]
  exact pos_of_mul_pos_left hv h.orientation.le


end Chambers.Ascend.Basin.Vale
