import AscendDuneGlass261
import AscendBasinWeight261
import AscendValeStream261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune

open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

namespace Load
open FourCycles Joint
open Basin.Vale.Scalar (air air_D air_pos channel channel_D channel_start stream_up)
variable {m:Maps} {p:Params} {d:Point} {D:Point→ℝ} {u:Point} {x y:ℝ}

structure Driver (p:Params) (d:Point) where
  shift : ℝ → ℝ
  smooth : ∀y,0<y→ContDiffAt ℝ 2 shift y
  positive : ∀y,0<y→0<shift y
  correction : Plane → ℝ
  rate : ∀{s:ℝ→Plane} {t:ℝ},HasDerivAt s (p.field.eval (s t)) t→0<(s t).2→
    HasDerivAt (correction ∘ s)
      (p.field.trace (s t)*correction (s t)+wedge (p.field.eval (s t)) (Joint.Regular.vector p d (s t))+
        shift (s t).2*(p.field.eval (s t)).2) t

def pressure (a:Driver p d) (y:ℝ):=air (1+2*p.q) y * channel p.A (1+2*p.q) a.shift y
theorem pressure_D (h:Sun p) (a:Driver p d) (hy:0<y) :
    HasDerivAt (pressure a) (a.shift y+(1+2*p.q)*pressure a y/y) y:=by
  apply ((air_D (k:=1+2*p.q) hy).fun_mul (channel_D (k:=1+2*p.q) h.pos a.smooth hy)).congr_deriv
  unfold pressure
  have he:=air_pos (1+2*p.q) y
  field_simp;ring
theorem pressure_pos (h:Sun p) (a:Driver p d) (hy:0<y) (hn:y≠p.A) :
    0<p.h y*pressure a y:=by
  let k:=1+2*p.q
  have hv {l r:ℝ} (hl:0<l) (hr:l<r): channel p.A k a.shift l<channel p.A k a.shift r:=by
    apply stream_up (fun z hz=>channel_D (k:=k) h.pos a.smooth hz) hl hr
    exact fun z hz=>div_pos (a.positive _ (hl.trans hz.1)) (air_pos _ _)
  rcases hn.lt_or_gt with hh|hh
  · have hv:=hv hy hh
    rw [channel_start] at hv
    exact mul_pos_of_neg_of_neg
      (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hh) (add_pos zero_lt_one hy)) hy)
      (mul_neg_of_pos_of_neg (air_pos _ _) hv)
  have hv:=hv h.pos hh
  rw [channel_start] at hv
  exact mul_pos (div_pos (mul_pos (sub_pos.mpr hh) (add_pos zero_lt_one hy)) hy)
    (mul_pos (air_pos _ _) hv)
theorem trace_split (h : Sun p) (z : Plane) (hy : 0<z.2) :
    p.field.trace z=p.h z.2+(1+2*p.q)*(p.field.eval z).2/z.2 := by
  have := h.left
  simp only [Params.h,Params.field,Field.trace,Field.eval,Poly.eval,Poly.dx,Poly.dy]
  field_simp;ring

def liftPressure (m:Maps) (p:Params) (u d:Point) (a:Driver p d) (t:ℝ) :=
  m.weight p u t * (a.correction (m.run u t)-wedge (p.field.eval (m.run u t)) (m.column u d t)
   - pressure a (m.run u t).2)

theorem lift_D (h : Joint.Regular m p D u) (hp : Sun p) (hu : u.2=base p) (a:Driver p d)
    {t : ℝ} (ht : t∈Icc 0 (m.time u)) :
    HasDerivAt (liftPressure m p u d a) (m.weight p u t*(p.h (m.run u t).2*pressure a (m.run u t).2)) t := by
  have he := h.columnD ht d
  have hs := h.solution ht
  have hw := h.weightD ht
  rw [hu,original] at he hs hw
  have ha := (a.rate hs (h.upper t ht)).fun_sub (Retention.variation_rate p.field hs he)
  have hb := (pressure_D hp a (h.upper t ht)).comp t hs.snd
  apply (hw.fun_mul (ha.fun_sub hb)).congr_deriv
  rw [trace_split hp _ (h.upper t ht)]
  dsimp
  ring


private theorem rate_zero_pulse {s : Set ℝ} {f : ℝ → ℝ} {b x d : ℝ}
    (he : EqOn f (fun _ => b) s) (hc : UniqueDiffOn ℝ s) (hx : x∈s) (hd : HasDerivAt f d x) : d=0 := by
  have hb : HasDerivWithinAt f 0 s x := (hasDerivWithinAt_const x s b).congr he (he hx)
  exact (hd.hasDerivWithinAt.derivWithin (hc x hx)).symm.trans (hb.derivWithin (hc x hx))

theorem strong_pressure_gain (h : Joint.Regular m p D u) (hp : Sun p) (hu : u.2=base p) (a:Driver p d) :
    liftPressure m p u d a 0 < liftPressure m p u d a (m.time u) := by
  let f := liftPressure m p u d a
  let T := m.time u
  have ht : 0<T := h.period_pos
  have h₀ : (0:ℝ)∈Icc 0 T := ⟨le_rfl,ht.le⟩
  have hT : T∈Icc 0 T := ⟨ht.le,le_rfl⟩
  have hd (t : ℝ) (ht : t∈Icc 0 T) := lift_D h hp hu a ht
  have hm : MonotoneOn f (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    intro t ht
    have hb := interior_subset ht
    rw [(hd t hb).deriv]
    by_cases he : (m.run u t).2=p.A
    · rw [he];simp [Params.h]
    exact (mul_pos (Real.exp_pos _) (pressure_pos hp a (h.upper t hb) he)).le
  by_contra! hn
  have hc : EqOn f (fun _ => f 0) (Icc 0 T) := fun _ ht =>
    le_antisymm ((hm ht hT ht.2).trans hn) (hm h₀ ht ht.1)
  have hy : EqOn (fun t => (m.run u t).2) (fun _ => p.A) (Icc 0 T) := by
    intro t hz
    by_contra he
    have hx := rate_zero_pulse hc (uniqueDiffOn_Icc ht) hz (hd t hz)
    exact (mul_pos (Real.exp_pos _) (pressure_pos hp a (h.upper t hz) he)).ne' hx
  have hh : EqOn (fun t => (m.run u t).1) (fun _ => -p.t) (Icc 0 T) := by
    intro t h'
    have hv := rate_zero_pulse hy (uniqueDiffOn_Icc ht) h' (h.solution h').snd
    rw [hu,original,p.field_eval] at hv
    change (m.run u t).1*(m.run u t).2+p.A/(1+2*p.q)=0 at hv
    rw [show (m.run u t).2=p.A from hy h',div_eq_mul_inv] at hv
    apply mul_right_cancel₀ hp.pos.ne'
    unfold Params.t;linarith only [hv]
  have hg := h.solution h₀
  have he : m.run u 0=m.sec u := h.start.self_of_nhds
  rw [he] at hg
  have hA := rate_zero_pulse hh (uniqueDiffOn_Icc ht) h₀ hg.fst
  have hB := rate_zero_pulse hy (uniqueDiffOn_Icc ht) h₀ hg.snd
  have hh := h.orientation
  rw [Maps.normal,wedge,hA,hB] at hh
  simp at hh

theorem positive (h : Joint.Regular m p D u) (hp : Sun p) (hu : u.2=base p) (a:Driver p d)
    (hz : D u=0) (hr : Motion.col D rad u=0) : 0<Motion.col D d u := by
  have he := strong_pressure_gain h hp hu a
  have h₀ : m.run u 0=m.sec u := h.start.self_of_nhds
  simp only [liftPressure,h.terminal hz d,h.closed hz,Joint.Regular.weight_zero,
    Basin.weighted_unit h hz hr,h₀,one_mul,hu,original] at he
  have hv : 0<Motion.col D d u*m.normal p u := by
    unfold Motion.col Maps.normal
    rw [hu,original]
    unfold wedge at he ⊢
    dsimp at he ⊢
    linarith only [he]
  exact pos_of_mul_pos_left hv h.orientation.le


end Load
end Chambers.Ascend.Dune
