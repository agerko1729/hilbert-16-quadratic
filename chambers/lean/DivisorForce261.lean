import DivisorChart261
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! The factor W^(-4-mb) in the stereographic chart makes the
weighted divergence extend all the way to infinity when -4-mb
is zero or at least one. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Divisor.Gauge
open Chambers.Divisor.Chart
variable {f : Coeff} (C : Gauge f) {a : Plane}

def exponent := -4-C.dim*C.b
def safePower := C.exponent = 0 ∨ 1 ≤ C.exponent
def density (p : Plane) := W p ^ C.exponent * Real.exp (C.b * Real.log (C.U (m p)))
def force (p : Plane) := C.density p • K f p

theorem smooth_density (hs : C.safePower) (ha : C.U (m a) ≠ 0) : ContDiffAt ℝ 1 C.density a := by
  have hw : ContDiff ℝ 1 (fun p => W p ^ C.exponent) := by
    rcases hs with hs|hs
    · simp only [hs,Real.rpow_zero]; exact contDiff_const
    have he : ContDiff ℝ 1 W := by unfold W Affine.sq; fun_prop
    exact ContDiff.rpow_const_of_le (m:=1) he (by simpa using hs)
  exact hw.contDiffAt.mul (contDiffAt_const.mul ((C.smooth.comp smoothm).contDiffAt.log ha)).exp

theorem smooth_force (hs : C.safePower) (ha : C.U (m a) ≠ 0) : ContDiffAt ℝ 1 C.force a :=
  (C.smooth_density hs ha).smul (smoothK f).contDiffAt

theorem power_rate (hs : C.safePower) (hw : 0 ≤ W a) :
    HasDerivAt (fun t => W (Flux.ray a (K f a) t) ^ C.exponent)
      (-2*L f a*C.exponent*W a ^ C.exponent) 0 := by
  rcases hs with hs|hs
  · simpa [hs] using hasDerivAt_const (0:ℝ) (1:ℝ)
  let r := Flux.ray a (K f a)
  have hr : r 0 = a := by simp [r,Flux.ray]
  have hd : HasDerivAt (W ∘ r) (-2*(W a * L f a)) 0 := by
    have he := (Sense.rrule (Flux.ray_deriv a (K f a) 0)).const_sub 1
    refine he.congr_deriv ?_
    rw [show Flux.ray a (K f a) 0 = a from hr,radial_rate]; ring
  refine (hd.rpow_const (.inr hs)).congr_deriv ?_
  simp only [Function.comp_apply,hr]
  rcases eq_or_lt_of_le hw with hw|hw
  · rw [←hw,Real.zero_rpow (by linarith : C.exponent ≠ 0)]; ring
  rw [Real.rpow_sub hw,Real.rpow_one]
  field_simp

theorem density_rate (hs : C.safePower) (hw : 0 ≤ W a) (ha : C.U (m a) ≠ 0) :
    fderiv ℝ C.density a (K f a) = C.density a *
      (8*L f a+2*R a*C.b*fderiv ℝ C.U (m a) (H f a,0)/C.U (m a)) := by
  let r := Flux.ray a (K f a)
  have hr : r 0 = a := by simp [r,Flux.ray]
  have hd : HasDerivAt r (K f a) 0 := Flux.ray_deriv _ _ _
  have hm : HasDerivAt (m ∘ r) (D a (K f a)) 0 := by simpa only [hr] using mrate hd
  have hu := (C.diff (m a)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hm (by simp [hr])
  have ht := ((hu.log (by simpa [hr] using ha)).const_mul C.b).exp
  have hb := (C.power_rate hs hw).fun_mul ht
  have he := ((C.smooth_density hs ha).differentiableAt one_ne_zero).hasFDerivAt
  have hv := (he.comp_hasDerivAt_of_eq 0 hd hr.symm).unique hb
  rw [hv]
  simp only [Function.comp_apply,hr,show Flux.ray a (K f a) 0 = a from hr,
    project,map_sub,map_smul,smul_eq_mul,C.euler,density,exponent]
  field_simp; ring

theorem df (hs : C.safePower) (ha : C.U (m a) ≠ 0) (u : Plane) :
    fderiv ℝ C.force a u = C.density a • DK f a u + fderiv ℝ C.density a u • K f a := by
  let r := Flux.ray a u
  have hr : r 0 = a := by simp [r,Flux.ray]
  have hd : HasDerivAt r u 0 := Flux.ray_deriv _ _ _
  have he := ((C.smooth_force hs ha).differentiableAt one_ne_zero).hasFDerivAt
  have hg := ((C.smooth_density hs ha).differentiableAt one_ne_zero).hasFDerivAt
  have hh := (hg.comp_hasDerivAt_of_eq 0 hd hr.symm).smul (Krate (f:=f) hd)
  simpa only [Function.comp_apply,hr] using (he.comp_hasDerivAt_of_eq 0 hd hr.symm).unique hh

theorem div_force (hs : C.safePower) (hw : 0 ≤ W a) (ha : C.U (m a) ≠ 0) :
    Flux.div C.force a = (2*R a*C.density a/C.U (m a)) * psi f C.b C.U (m a) := by
  have he (x : Plane) : fderiv ℝ C.density a x =
      x.1*fderiv ℝ C.density a (1,0) + x.2*fderiv ℝ C.density a (0,1) := by
    rw [←smul_eq_mul,←smul_eq_mul,←map_smul,←map_smul,←map_add]
    congr 1
    ext <;> simp
  have ht : Flux.div C.force a = C.density a*(2*R a*Dulac.tau f (m a)-8*L f a)
      + fderiv ℝ C.density a (K f a) := by
    rw [Flux.div,Flux.trace,C.df hs ha,C.df hs ha,he (K f a),←divergence]
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst_add,Prod.snd_add]
    ring
  rw [ht,C.density_rate hs hw ha,psi,H]
  field_simp; ring

end Chambers.Divisor.Gauge
