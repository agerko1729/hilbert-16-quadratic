/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- Local copy of ChamberHermite.lean from the manuscript archive.
   Only imports have been renamed. -/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Hermite interpolation of a quadratic times a logarithm.
The derivative of a partial remainder gives the integral kernel. -/
open Set MeasureTheory
noncomputable section
namespace ChamberHermite

def D (r : ℝ) := 3*r/(1-2*r)
def B (r : ℝ) := D r*(1-r)
def a (r : ℝ) := D r*r
def S (r z : ℝ) := z^2+B r*z+a r
def u (r z : ℝ) := S r z * Real.log (1+z/r)
def b1 (r : ℝ) := a r/r
def b2 (r : ℝ) := B r/r-a r/(2*r^2)
def h (r z : ℝ) := b1 r*z+b2 r*z^2+(u r 1-b1 r-b2 r)*z^3

def kernel (r z s : ℝ) := s*(1-B r*s+a r*s^2)/((1+s)*(1+s*z))
def I (r z : ℝ) := ∫ s in 0..1/r, kernel r z s

variable {r z s : ℝ}

private theorem denominator (hr : 0<r) (hz : -r<z) (hs : s ∈ Icc 0 (1/r)) :
    0<1+s ∧ 0<1+s*z := by
  refine ⟨by linarith only [hs.1],?_⟩
  rcases hs.1.eq_or_lt with rfl|hp
  · simp
  linarith only [mul_lt_mul_of_pos_left hz hp,(le_div_iff₀ hr).mp hs.2]

theorem continuous_kernel (hr : 0<r) (hz : -r<z) : ContinuousOn (kernel r z) (Icc 0 (1/r)) := by
  unfold kernel
  refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
  intro s hs
  obtain ⟨ha,hb⟩ := denominator hr hz hs
  positivity

/-- Subtract the zero, linear and quadratic Taylor terms first, at the
variable scale s. Subtract the value at z=1 times z³ afterwards. -/
private def part (r z s : ℝ) :=
  S r z*Real.log (1+s*z)-a r*s*z-(B r*s-a r*s^2/2)*z^2

private theorem part_deriv (hn : 1+s*z ≠ 0) :
    HasDerivAt (part r z) (z^3*(1-B r*s+a r*s^2)/(1+s*z)) s := by
  have hl := (((hasDerivAt_id' s).mul_const z).const_add 1).log hn
  have h₁ := ((hasDerivAt_id' s).const_mul (a r)).mul_const z
  have h₂ := (((hasDerivAt_id' s).const_mul (B r)).sub
    ((((hasDerivAt_id' s).pow 2).const_mul (a r)).div_const 2)).mul_const (z^2)
  have h := ((hl.const_mul (S r z)).sub h₁).sub h₂
  refine h.congr_deriv ?_
  unfold S
  have hn' : 1+z*s≠0 := by rwa [mul_comm z]
  field_simp
  ring

private theorem part_end (r z : ℝ) :
    part r z (1/r)=u r z-b1 r*z-b2 r*z^2 := by
  unfold part u b1 b2
  rw [show 1+1/r*z=1+z/r by ring]
  ring

theorem identity (hr : 0<r) (hz : -r<z) :
    u r z - h r z = z^3*(1-z)*I r z := by
  have hr' : 0 ≤ 1/r := by positivity
  have hd (s : ℝ) (hs : s ∈ uIcc 0 (1/r)) :
      HasDerivAt (fun s => part r z s-z^3*part r 1 s) (z^3*(1-z)*kernel r z s) s := by
    rw [uIcc_of_le hr'] at hs
    obtain ⟨ha,hb⟩ := denominator hr hz hs
    have h₁ := part_deriv (r:=r) hb.ne'
    have h₂ := part_deriv (r:=r) (show 1+s*1≠0 by simpa only [mul_one] using ha.ne')
    refine (h₁.sub (h₂.const_mul (z^3))).congr_deriv ?_
    unfold kernel
    have hb' : 0<1+z*s := by rwa [mul_comm z]
    field_simp
    ring
  have hc := (continuous_kernel hr hz).intervalIntegrable_of_Icc (μ:=volume) hr'
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.const_mul (z^3*(1-z)))
  rw [intervalIntegral.integral_const_mul,part_end,part_end] at he
  simp only [part,zero_mul,add_zero,Real.log_one,mul_zero,zero_pow (by norm_num : (2:ℕ)≠0),zero_div,
    sub_zero,mul_one,one_pow] at he
  unfold I h
  linarith only [he]

/-- The exact minimum of the quadratic gives a strict lower
bound, so the interval from 1 to 5 alone suffices. -/
def minimum (r : ℝ) := 1 - 3*(1-r)^2/(4*(1-2*r))

theorem minimum_gt (hr : 0<r) (hR : r<1/5) : 1/5 < minimum r := by
  have hp : 0<4*(1-2*r) := by linarith
  have h₁ : 0<1-5*r := by linarith
  have h₂ : 0<1+3*r := by positivity
  have hv : 3*(1-r)^2/(4*(1-2*r))<4/5 :=
    (div_lt_iff₀ hp).mpr (by nlinarith only [mul_pos h₁ h₂])
  unfold minimum; linarith

theorem quadratic (hR : r<1/5) (s : ℝ) : minimum r ≤ 1-B r*s+a r*s^2 := by
  have hp : 0<1-2*r := by linarith
  have he : 1-B r*s+a r*s^2-minimum r=3*(2*r*s-(1-r))^2/(4*(1-2*r)) := by
    unfold B a D minimum
    field_simp
    ring
  rw [←sub_nonneg,he]
  positivity

private theorem weight (hs : s ∈ Icc 1 5) (hz : z≤1) (hp : 0<1+s*z) :
    5/36 ≤ s/((1+s)*(1+s*z)) := by
  have h₀ : 0<s := zero_lt_one.trans_le hs.1
  have ha : 0 ≤ (5-s)*(5*s-1) := mul_nonneg (sub_nonneg.mpr hs.2) (by linarith only [hs.1])
  have hb : 1+s*z ≤ 1+s := by linarith only [mul_le_mul_of_nonneg_left hz h₀.le]
  have hd : (1+s)*(1+s*z) ≤ (1+s)^2 := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  exact (le_div_iff₀ (by positivity)).mpr (by nlinarith only [hd,ha])

theorem integral_lower (hr : 0<r) (hR : r<1/5) (hz : -r<z) (hZ : z<1) : 1/9 < I r z := by
  have hu : 5 ≤ 1/r := (le_div_iff₀ hr).mpr (by linarith)
  have h₁ : (1:ℝ) ≤ 5 := by norm_num
  have hs : Icc (1:ℝ) 5 ⊆ Icc 0 (1/r) := Icc_subset_Icc zero_le_one hu
  have hc := continuous_kernel hr hz
  have hm := minimum_gt hr hR
  have hm' : 0≤minimum r := by linarith
  have hn (t : ℝ) (ht : t ∈ Icc 0 (1/r)) : 0 ≤ kernel r z t := by
    obtain ⟨u,v⟩ := denominator hr hz ht
    exact div_nonneg (mul_nonneg ht.1 (hm'.trans (quadratic hR t))) (mul_pos u v).le
  have hcomp (t : ℝ) (ht : t ∈ Icc 1 5) : 5/36*minimum r ≤ kernel r z t := by
    have hw := weight ht hZ.le (denominator hr hz (hs ht)).2
    have he : kernel r z t = (t/((1+t)*(1+t*z)))*(1-B r*t+a r*t^2) := by unfold kernel; ring
    rw [he]
    exact mul_le_mul hw (quadratic hR t) hm' ((by norm_num : (0:ℝ)≤5/36).trans hw)
  have hlow := intervalIntegral.integral_mono_on h₁ intervalIntegrable_const
    ((hc.mono hs).intervalIntegrable_of_Icc (μ:=volume) h₁) hcomp
  have hinc : (∫ s in 1..5, kernel r z s) ≤ I r z := by
    apply intervalIntegral.integral_mono_interval zero_le_one h₁ hu _
      (hc.intervalIntegrable_of_Icc (by positivity))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using hn t ⟨ht.1.le,ht.2⟩
  rw [intervalIntegral.integral_const,smul_eq_mul] at hlow
  linarith only [hm,hinc,hlow]

theorem strict (hr : 0<r) (hR : r<1/5) (hz : -r<z) (hZ : z<1) (hne : z≠0) :
    z^4*(1-z)/9 < z*(u r z-h r z) := by
  have hu := sub_pos.mpr hZ
  have hp : 0 < z^4*(1-z) := by positivity
  rw [identity hr hz]
  linarith only [mul_lt_mul_of_pos_left (integral_lower hr hR hz hZ) hp]

theorem bound (hr : 0<r) (hR : r<1/5) (hz : -r<z) (hZ : z<1) :
    z^4*(1-z)/9 ≤ z*(u r z-h r z) := by
  rcases eq_or_ne z 0 with rfl|hne
  · norm_num
  exact (strict hr hR hz hZ hne).le

end ChamberHermite
