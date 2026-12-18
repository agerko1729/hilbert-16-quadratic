import ReciprocalNo261
import Clock261

/-! Lyapunov gains with a variable exponential parameter.
The correction to the potential is continuous even at zero height. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Chart.Gain

structure Scale where
  c : ℝ → ℝ
  c' : ℝ → ℝ
  pos : ∀ t, 0 < c t
  cont : Continuous c'
  slope : ∀ t, HasDerivAt c (c' t) t

variable {f : Coeff} {z : ℝ → Space} {t : ℝ} {p : Space}
theorem continuous_H (hk : 1 < f 3) : Continuous (H f) :=
  (Real.continuous_rpow_const (by unfold m;linarith)).comp (continuous_id.pow 2)
theorem continuous_V (hk : 1 < f 3) : Continuous (V f) := by
  have hc (k : ℕ) : Continuous (piece f k) := (((continuous_H hk).pow 2).neg.mul (continuous_id.pow k)).div_const _
  unfold V;fun_prop

namespace Scale
variable (a : Scale)
theorem continuous_c : Continuous a.c :=
  continuous_iff_continuousAt.mpr fun t => (a.slope t).continuousAt
def rhs (f : Coeff) (x : ℝ) := 2*a.c x*a.c' x*V f x
theorem continuous_rhs (hk : 1 < f 3) : Continuous (a.rhs f) :=
  ((continuous_const.mul a.continuous_c).mul a.cont).mul (continuous_V hk)
def integral (f : Coeff) (x : ℝ) := ∫ t in (0:ℝ)..x, a.rhs f t
theorem derivative (hk : 1 < f 3) (x : ℝ) :
    HasDerivAt (a.integral f) (a.rhs f x) x :=
  intervalIntegral.integral_hasDerivAt_right ((a.continuous_rhs hk).intervalIntegrable _ _)
    ((a.continuous_rhs hk).stronglyMeasurableAtFilter _ _) (a.continuous_rhs hk).continuousAt
def exponent (f : Coeff) (q : Space) := E f (a.c (Z q)) q-a.integral f (Z q)
def energy (f : Coeff) (q : Space) := (a.c (Z q)*W f q-1)*Real.exp (a.exponent f q)
def sufficient (f : Coeff) (q : Space) :=
  a.c (Z q)*test f (a.c (Z q)) (Z q)-a.c' (Z q)*Z q*X f q

theorem rate (hf : Rect f) (hk : 1 < f 3)
    (hz : Trajectory f z) (hy : (z t).1.2 ≠ 0) (hw : (z t).2 ≠ 0) :
    HasDerivAt (a.energy f ∘ z)
      ((z t).1.2*a.c (Z (z t))*Real.exp (a.exponent f (z t))*a.sufficient f (z t)*(W f (z t))^2) t := by
  have hr := rate_Z hf hz hy
  have hc := (a.slope _).comp t hr
  have he := (a.derivative hk _).comp t hr
  have ha := hc.mul (rate_W hf hz hy hw)
  have hb := (hc.pow 2).mul (rate_V hf hk hz hy hw)
  apply ((ha.sub_const 1).mul ((ha.add hb).sub he).exp).congr_deriv
  simp only [Function.comp_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.pow_apply,
    exponent,E,sufficient,test,rhs,Nat.cast_ofNat,Nat.reduceSub]
  ring

theorem smooth (hk : 1 < f 3) (hy : p.1.2 ≠ 0) : ContinuousAt (a.energy f) p := by
  have hZ : ContinuousAt Z p := continuousAt_snd.div continuousAt_fst.snd hy
  have hX : ContinuousAt (X f) p := (continuousAt_fst.fst.div continuousAt_fst.snd hy).add
    (continuousAt_const.mul (hZ.pow 2))
  have hW : ContinuousAt (W f) p := ((continuous_H hk).continuousAt.comp hZ).mul hX
  have hc := a.continuous_c
  have hd : Continuous (a.integral f) := continuous_iff_continuousAt.mpr fun x => (a.derivative hk x).continuousAt
  have he := continuous_V hk
  unfold energy exponent E
  fun_prop

theorem boundary (hk : 1 < f 3) (hw : p.2 = 0) : a.energy f p = -1 := by
  have hm : 0 < m f := by unfold m;linarith
  simp [energy,exponent,E,W,V,piece,H,Z,hw,integral,Real.zero_rpow hm.ne']

end Scale
end Chambers.Chart.Gain
