import DivisorPert261
import DivisorSphere261
import SpiralTrack261

/-! For any positive chart exponent the perturbed divergence
has a continuous extension to zero perturbation. A positive
floor for the divisor lets us apply continuity under integration. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Divisor.Gauge
open Chambers.Divisor.Chart
variable {f : Coeff} (C : Gauge f) {a : Plane} {δ b : ℝ}

def base (z : ℝ × Plane) := max 0 (W z.2) + |z.1|
def err (z : ℝ × Plane) := (|z.1|/base z)* (base z)^C.exponent
def clip (b : ℝ) (a : Plane) := max b (C.U (m a))
def adjusted (b : ℝ) (z : ℝ × Plane) :=
  Real.exp (C.b * Real.log (C.clip b z.2)) *
    ((base z)^C.exponent * (2*R z.2/C.clip b z.2*psi f C.b C.U (m z.2)) +
      2*L f z.2*C.exponent*C.err z)
def average (b : ℝ) (z : ℝ × Plane) :=
  ∫ s in (0:ℝ)..1, s*C.adjusted b (z.1,s • z.2)

theorem base_le (z : ℝ × Plane) : |z.1| ≤ base z := le_add_of_nonneg_left (le_max_left _ _)
theorem base_cont : Continuous base := by unfold base W Affine.sq; fun_prop

theorem cpower (h : 0 < C.exponent) : Continuous (fun z => (base z)^C.exponent) :=
  base_cont.rpow_const fun _ => .inr h.le

theorem cerr (h : 0 < C.exponent) : Continuous C.err := by
  apply continuous_iff_continuousAt.mpr
  intro z
  rcases eq_or_ne (base z) 0 with hz|hz
  swap
  · exact (continuous_fst.abs.continuousAt.div base_cont.continuousAt hz).mul (C.cpower h).continuousAt
  have he : C.err z = 0 := by simp [err,hz]
  change Tendsto C.err (𝓝 z) (𝓝 (C.err z))
  rw [he]
  have hp : Tendsto (fun z => (base z)^C.exponent) (𝓝 z) (𝓝 0) := by
    simpa [hz,h.ne'] using (C.cpower h).tendsto z
  apply squeeze_zero _ _ hp
  · intro x
    have ha := (abs_nonneg _).trans (base_le x)
    exact mul_nonneg (div_nonneg (abs_nonneg _) ha) (Real.rpow_nonneg ha _)
  intro x
  rcases eq_or_lt_of_le ((abs_nonneg _).trans (base_le x)) with ha|ha
  · simp [err,←ha,h.ne']
  exact mul_le_of_le_one_left (Real.rpow_nonneg ha.le _) ((div_le_one ha).mpr (base_le _))

theorem cadjusted (h : 0 < C.exponent) (hb : 0 < b) : Continuous (C.adjusted b) := by
  have hd : Continuous (fun x => psi f C.b C.U x) := by
    unfold psi
    have ht : Continuous (Dulac.tau f) := by unfold Dulac.tau; fun_prop
    have hr : Continuous (fun z : Space => (hom f z.1 z.2,(0:ℝ))) := by unfold hom; fun_prop
    exact (C.smooth.continuous.mul ht).add
      (continuous_const.mul ((C.smooth.continuous_fderiv one_ne_zero).clm_apply hr))
  have hh : Continuous (fun z : ℝ × Plane => C.clip b z.2) :=
    continuous_const.max (C.smooth.continuous.comp (smoothm.continuous.comp continuous_snd))
  have hn (z : ℝ × Plane) : C.clip b z.2 ≠ 0 := (hb.trans_le (le_max_left _ _)).ne'
  have hR : Continuous (fun z : ℝ × Plane => R z.2) := by unfold R Affine.sq; fun_prop
  have hL : Continuous (fun z : ℝ × Plane => L f z.2) := by unfold L H m hom W Affine.sq Collar.dot; fun_prop
  exact (Real.continuous_exp.comp (continuous_const.mul (hh.log hn))).mul
    (((C.cpower h).mul (((continuous_const.mul hR).div hh hn).mul
      (hd.comp (smoothm.continuous.comp continuous_snd)))).add
      (((continuous_const.mul hL).mul continuous_const).mul (C.cerr h)))

theorem caverage (h : 0 < C.exponent) (hb : 0 < b) : Continuous (C.average b) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  have hc := C.cadjusted h hb
  fun_prop

theorem adjusted_eq (hw : 0 ≤ W a) (hb : 0 < b) (ha : b ≤ C.U (m a)) (hd : 0 < δ) :
    C.adjusted b (δ,a) = Flux.div (C.V δ) a := by
  rw [C.divV hd hw (hb.trans_le ha).ne']
  simp only [adjusted,clip,base,err,max_eq_right hw,max_eq_right ha,abs_of_pos hd,ρ]
  ring

theorem adjusted_base (hw : 0 ≤ W a) (ha : b ≤ C.U (m a)) :
    C.adjusted b (0,a) = (2*R a*C.density a/C.U (m a)) * psi f C.b C.U (m a) := by
  simp only [adjusted,clip,base,err,max_eq_right hw,max_eq_right ha,abs_zero,zero_div,zero_mul,
    mul_zero,add_zero,density]
  ring

end Chambers.Divisor.Gauge
