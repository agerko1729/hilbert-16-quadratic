import RootsNode261
import RootsFrame261
import TripleSplit261

/-! Interpolation within either sign of the transverse constant. -/
open Set
noncomputable section
namespace Chambers.FourRoots.Row
open Chambers.Affine Chart Duet Duet.Hyper
open Duet.Hyper.Data (mix)
variable {w z : Row} {W : ℝ → Row} {t : ℝ}

structure Motion (W : ℝ → Row) (t : ℝ) : Prop where
  k : ContinuousAt (fun t => (W t).k) t
  a : ContinuousAt (fun t => (W t).a) t
  x : ContinuousAt (fun t => (W t).x) t
  u : ContinuousAt (fun t => (W t).u) t
  y : ContinuousAt (fun t => (W t).y) t
  v : ContinuousAt (fun t => (W t).v) t

theorem Motion.field (h : Motion W t) (hn : (W t).a ≠ 0) :
    ContinuousAt (fun t => (W t).base) t := by
  obtain ⟨hk,ha,hx,hu,hy,hv⟩ := h
  have hn₂ := pow_ne_zero 2 hn
  apply continuousAt_pi.mpr; intro i
  fin_cases i <;> simp [base,data,Data.make,rect,Data.j,Data.d,Data.e,Data.c] <;> fun_prop (disch := assumption)

set_option maxHeartbeats 800000 in
private theorem needs {f : ℝ → Coeff} {u : ℝ → Plane} (hf : ContinuousAt f t) (hu : ContinuousAt u t) :
    ContinuousAt (fun r => Tilt.need (f r) (u r)) t := by
  have hc : Continuous (fun x : Coeff × Plane => Tilt.need x.1 x.2) :=
    (Zeros.tr_continuous.abs.add (continuous_const.mul (Real.continuous_sqrt.comp Zeros.det_continuous))).add
      continuous_const
  exact hc.continuousAt.comp (f:=fun r => (f r,u r)) (hf.prodMk hu)

private theorem shifts {f : ℝ → Coeff} {u : ℝ → ℝ} (hf : ContinuousAt f t) (hu : ContinuousAt u t) :
    ContinuousAt (fun r => Tilt.move (f r) (u r)) t := by
  have hc : Continuous (fun v : Coeff × ℝ => Tilt.move v.1 v.2) :=
    SaddleForm.left_cont continuous_fst (by unfold Tilt.matrix; fun_prop)
  exact hc.continuousAt.comp (f:=fun r => (f r,u r)) (hf.prodMk hu)

private theorem points {a x : ℝ → ℝ} (ha : ContinuousAt a t) (hx : ContinuousAt x t) (hn : x t ≠ 0) :
    ContinuousAt (fun r => pt (a r) (x r)) t := hx.prodMk (ha.neg.div hx hn)

theorem Motion.total (h : Motion W t) (hs : Shape (W t)) :
    ContinuousAt (fun t => (W t).total) t := by
  have hj := h.field hs.angle
  have hp := needs hj (points h.a h.x hs.hx.ne)
  have hq := needs hj (points h.a h.y hs.h₃.ne)
  have hr := needs hj (points h.a h.v hs.h₄.ne')
  unfold Row.total Row.p Row.q Row.r
  exact (hp.add hq).add hr

theorem Motion.nodes (h : Motion W t) (hs : Shape (W t)) :
    ContinuousAt (fun t => (W t).chosen) t := by
  have hu : ContinuousAt (fun t => (W t).shear) t := ((h.v.sub h.x).mul (h.total hs)).div h.a hs.angle
  unfold chosen form
  exact shifts (h.field hs.angle) hu

def line (w z : Row) (t : ℝ) : Row :=
  ⟨mix w.k z.k t,mix w.a z.a t,mix w.x z.x t,mix w.u z.u t,mix w.y z.y t,mix w.v z.v t⟩

theorem mix_lt {a b c d : ℝ} (ha : a < c) (hb : b < d) (ht : t ∈ Icc 0 1) :
    mix a b t < mix c d t := by
  unfold mix
  linarith only [mix_pos (sub_pos.mpr ha) (sub_pos.mpr hb) ht]

theorem Shape.line (hw : w.Shape) (hz : z.Shape) (ha : 0 < w.a*z.a) (ht : t ∈ Icc 0 1) :
    (Row.line w z t).Shape := by
  refine ⟨?_,right_ne_zero_of_mul (Data.same_sign ha ht).ne',
    mix_lt hw.h₁ hz.h₁ ht,mix_lt hw.h₂ hz.h₂ ht,?_,mix_pos hw.h₄ hz.h₄ ht⟩
  · simpa [Row.line,mix] using mix_lt hw.high hz.high ht
  simpa [Row.line,mix] using mix_lt hw.h₃ hz.h₃ ht

theorem Shape.path (hw : w.Shape) (hz : z.Shape) (ha : 0 < w.a*z.a) : JoinedIn U w.chosen z.chosen := by
  have hc (t : ℝ) : Motion (Row.line w z) t := by constructor <;> unfold Row.line mix <;> fun_prop
  have he : ContinuousOn (fun t => (Row.line w z t).chosen) (Icc 0 1) :=
    fun t ht => ((hc t).nodes (hw.line hz ha ht)).continuousWithinAt
  apply JoinedIn.ofLine he (by simp [Row.line,mix]) (by simp [Row.line,mix])
  rintro _ ⟨t,ht,rfl⟩; exact (hw.line hz ha ht).regular

def sample (a : ℝ) : Row := ⟨2,a,-3,-2,-1,1⟩
theorem sample_shape {a : ℝ} (h : a ≠ 0) : (sample a).Shape := by
  constructor <;> norm_num [sample,h]

end Chambers.FourRoots.Row

namespace Chambers.AlignTrio
open FourRoots.Row
variable {f : Coeff}

theorem Leftward.joined (h : Leftward f) (hf : f ∈ U) (ho : Wheel.NoOrbit f) :
    JoinedIn U f (sample 1).chosen ∨ JoinedIn U f (sample (-1)).chosen := by
  obtain ⟨hc,ha,hk,p,q,r,hp,hq,hx,hy,hv⟩ := h
  obtain ⟨w,hw,he,h₁,h₂,h₃,h₄⟩ := FourRoots.extract hc ha hk
    ⟨hp.1.1,hp.1.2.1⟩ ⟨hq.1.1,hq.1.2.1⟩ ⟨hp.2.1,hp.2.2.1⟩ hx hy hv
  have ht : w.Positive (f 4) := by unfold Positive; rw [h₁,h₂,h₃,h₄]; exact ⟨hp.1.2.2,hq.1.2.2,hp.2.2.2⟩
  have hj := hw.joined _ (by rwa [h₄]) (by rwa [h₄]) ht
  rw [h₄] at hj
  rcases lt_or_gt_of_ne ha with ha|ha
  · exact .inr (hj.trans (hw.path (sample_shape (by norm_num)) (by simpa [sample,he] using ha)))
  exact .inl (hj.trans (hw.path (sample_shape one_ne_zero) (by simpa [sample,he] using ha)))

end Chambers.AlignTrio