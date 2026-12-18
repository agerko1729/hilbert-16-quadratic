import SecSlice261

/-! Continuity in both the angular factor and the
twelve physical coefficients. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecPair.Slice
open Node Node.Elliptic Chambers.Affine Wheel Gauge
variable {w : Slice}

theorem duration_cont (h : 0<w.rate) : ContinuousAt duration w := by
  have hu : Continuous (fun w : Slice => tr w.f 0) := by unfold f tr;fun_prop
  have hv : Continuous rate := by unfold rate pace x u jac f;fun_prop
  exact hu.continuousAt.div hv.continuousAt h.ne'

theorem left_cont : Continuous (fun v : Coeff × Matrix2 => leftPair v.1 v.2) :=
  SaddleForm.left_cont continuous_fst continuous_snd

theorem back_cont (h : 0<w.rate) : ContinuousAt back w := by
  have hv : ContinuousAt matrix w := by
    have ht := duration_cont h
    unfold matrix L x u;fun_prop
  have hc : ContinuousAt (fun w : Slice => (w.f,w.matrix)) w := continuousAt_fst.prodMk hv
  change ContinuousAt ((fun v : Coeff × Matrix2 => leftPair v.1 v.2) ∘ (fun w : Slice => (w.f,w.matrix))) w
  exact left_cont.continuousAt.comp hc

theorem Valid.c_cont (h : w.Valid) : ContinuousAt c w := by
  have hv : Continuous (fun f : Coeff => Real.sqrt (det f 0)) := by unfold det;fun_prop
  exact (hv.continuousAt.comp (back_cont h.hz)).inv₀ (Real.sqrt_pos.mpr h.weak.sole.2.1).ne'

theorem Valid.raw_cont (h : w.Valid) : ContinuousAt raw w := by
  have hv : Continuous (fun k : Coeff => ((peg 1,act (jac k 0) (peg 1)):Matrix2)) := by unfold act jac;fun_prop
  exact hv.continuousAt.comp (h.c_cont.smul (back_cont h.hz))

theorem Valid.A_cont (h : w.Valid) : ContinuousAt A w := by
  have he : Continuous (fun M : Matrix2 => determinant M) := by unfold determinant wedge;fun_prop
  have hu : Continuous (fun M : Matrix2 => adj M) := by unfold adj;fun_prop
  exact ((he.continuousAt.comp h.raw_cont).inv₀ h.frame.2.1.ne').smul (hu.continuousAt.comp h.raw_cont)

theorem Valid.snap_cont (h : w.Valid) : ContinuousAt W w :=
  change_contAt h.A_cont continuousAt_const (h.c_cont.smul (back_cont h.hz)) h.direct.ne'

theorem Valid.angle_cont (h : w.Valid) : ContinuousAt atTime w := by
  have hz : ContinuousAt duration w := duration_cont h.hz
  exact hz.div (h.raw_cont.snd.snd.add hz) (add_pos_of_pos_of_nonneg h.height_frame h.time).ne'

theorem Valid.cont (h : w.Valid) : ContinuousAt model w := by
  have hk : ContinuousAt k w := h.raw_cont.snd.snd
  have hj : ContinuousAt j w := h.raw_cont.snd.fst
  have hw : ContinuousAt W w := h.snap_cont
  have hx : ContinuousAt X w := by unfold X x;fun_prop
  have hu : ContinuousAt Y w := by unfold Y x u;fun_prop
  have hv (i : Fin 12) : ContinuousAt (fun w : Slice => w.W i) w := (continuous_apply i).continuousAt.comp hw
  exact (hx.prodMk hu).prodMk (((hv 10).sub hx).prodMk (hv 11).neg)

theorem pace_cont : Continuous slope := by unfold slope pace x u f jac;fun_prop

end Chambers.SecPair.Slice
