import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A clock bounded below by a strictly positive speed works globally
on a compactified trajectory, including on entire connecting arcs. -/
open Filter Set Function
open scoped Topology
noncomputable section
namespace Chambers

def duration (a : ℝ → ℝ) (t : ℝ) := ∫ s in (0:ℝ)..t, a s

theorem duration_deriv {a : ℝ → ℝ} (ha : Continuous a) (t : ℝ) :
    HasDerivAt (duration a) (a t) t :=
  intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable _ _)
    (ha.stronglyMeasurableAtFilter _ _) ha.continuousAt

structure Speed (a : ℝ → ℝ) : Prop where
  continuous : Continuous a
  lower : ∃ c : ℝ, 0 < c ∧ ∀ s, c ≤ a s

namespace Speed

variable {a : ℝ → ℝ} (h : Speed a)
include h

theorem pos (t : ℝ) : 0 < a t := by
  obtain ⟨c,hc,ha⟩ := h.lower
  exact lt_of_lt_of_le hc (ha t)

theorem mono : StrictMono (duration a) := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(duration_deriv h.continuous t).deriv]
  exact h.pos t

theorem surj : Surjective (duration a) := by
  obtain ⟨c,hc,ha⟩ := h.lower
  let g : ℝ → ℝ := fun t => duration a t - c*t
  have hd (t : ℝ) : HasDerivAt g (a t-c) t := by
    have hh := (duration_deriv h.continuous t).sub ((hasDerivAt_id' t).const_mul c)
    rw [mul_one] at hh
    exact hh
  have hg : Monotone g := monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
    (fun t => by rw [(hd t).deriv]; exact sub_nonneg.mpr (ha t))
  have h₀ : duration a 0 = 0 := by simp [duration]
  have hcont : Continuous (duration a) :=
    continuous_iff_continuousAt.2 fun t => (duration_deriv h.continuous t).continuousAt
  intro b
  have hb : c * (b/c) = b := mul_div_cancel₀ _ hc.ne'
  rcases le_total 0 b with hpos | hneg
  · have h0 : 0 ≤ b/c := div_nonneg hpos hc.le
    have hx := hg h0
    simp only [g,h₀,mul_zero,sub_zero,hb] at hx
    obtain ⟨t,_,ht⟩ := intermediate_value_Icc h0 hcont.continuousOn
      (show b ∈ Icc (duration a 0) (duration a (b/c)) from ⟨by rwa [h₀], by linarith⟩)
    exact ⟨t,ht⟩
  · have h0 : b/c ≤ 0 := div_nonpos_of_nonpos_of_nonneg hneg hc.le
    have hx := hg h0
    simp only [g,h₀,mul_zero,sub_zero,hb] at hx
    obtain ⟨t,_,ht⟩ := intermediate_value_Icc h0 hcont.continuousOn
      (show b ∈ Icc (duration a (b/c)) (duration a 0) from ⟨by linarith, by rwa [h₀]⟩)
    exact ⟨t,ht⟩

def iso : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective (duration a) h.mono h.surj

theorem deriv (t : ℝ) : HasDerivAt h.iso (a t) t := duration_deriv h.continuous t

theorem backwards (t : ℝ) : HasDerivAt h.iso.symm (a (h.iso.symm t))⁻¹ t :=
  HasDerivAt.of_local_left_inverse h.iso.symm.continuous.continuousAt (h.deriv _)
    (h.pos _).ne' (Eventually.of_forall h.iso.apply_symm_apply)

theorem zero : h.iso 0 = 0 := by change duration a 0 = 0; simp [duration]
theorem zero_inv : h.iso.symm 0 = 0 := by
  exact h.iso.injective ((h.iso.apply_symm_apply 0).trans h.zero.symm)

theorem periodic {T : ℝ} (hp : Periodic a T) (t : ℝ) :
    h.iso (t + T) = h.iso t + h.iso T := by
  let g : ℝ → ℝ := fun s => h.iso (s+T) - h.iso s
  have hd (s : ℝ) : HasDerivAt g 0 s := by
    have ht := ((h.deriv (s+T)).comp s ((hasDerivAt_id' s).add_const T)).sub (h.deriv s)
    rw [hp, mul_one, sub_self] at ht
    exact ht
  have he : g t = g 0 := by
    have inc := monotone_of_deriv_nonneg (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv.ge)
    have dec := antitone_of_deriv_nonpos (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv.le)
    rcases le_total 0 t with ht | ht
    · exact le_antisymm (dec ht) (inc ht)
    · exact le_antisymm (inc ht) (dec ht)
  simp only [g,zero_add,h.zero,sub_zero] at he
  linarith

theorem shift {T : ℝ} (hp : Periodic a T) (t : ℝ) :
    h.iso.symm (t + h.iso T) = h.iso.symm t + T := by
  apply h.iso.injective
  rw [h.periodic hp, h.iso.apply_symm_apply, h.iso.apply_symm_apply]

end Speed
end Chambers
