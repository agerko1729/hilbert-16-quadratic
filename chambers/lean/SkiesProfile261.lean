import SkiesPhase261
import SkiesReturn261
import WheelNest261

/-! Realization in the node chart, keeping both signs of the damping
constant and all four simple finite equilibria. -/
open Set Filter Function
noncomputable section
namespace Chambers.Trine.Data
open Chambers.Affine Chart Skies Wheel
variable (w : Data)

def profileC : FourCycles.Perko.Chart := ⟨w.k,w.m,w.f 5,w.D,w.f 2,w.f 0,1⟩

theorem poly₁ (x : ℝ) : Model.poly w.profileC x = -w.U₁ x := by
  unfold Model.poly profileC U₁ m N D;ring
theorem poly₂ (x : ℝ) : Model.poly (turned w.profileC) x = w.U₂ x := by
  unfold Model.poly profileC turned U₂ m N D;ring

namespace Roots
variable {w} (h : w.Roots)
include h

theorem grad : w.f 1=w.D := by
  unfold f F; rw [h.one.rectangle]
  simp [rect,row,D,FourRoots.Row.data,Duet.Hyper.Data.d,h.posK.ne'];ring

theorem shear : w.f 4=w.m := by unfold f F;rw [h.one.rectangle];simp [rect]

theorem spec : field w.f=w.profileC.field := by
  obtain ⟨a,b,c,d,e⟩ := h.chart.1
  have hh : w.f 6=1 := w.param 1
  simp [field,profileC,FourCycles.Perko.Chart.field,a,b,c,d,e,h.k_id,h.grad,h.shear,hh]

theorem force₁ (x : ℝ) (hx : x≠0) : x^2*w.profileC.R x⁻¹ = Gain.R w.f x := by
  have hh : w.f 6=1 := w.param 1
  simp only [profileC,FourCycles.Perko.Chart.R,FourCycles.Perko.Chart.field,FourCycles.Poly.eval,
    Gain.R,h.k_id,h.grad,h.shear,hh]
  field_simp;ring

theorem force₂ (x : ℝ) (hx : x≠0) : x^2*(turned w.profileC).R x⁻¹ = Gain.R w.f (-x) := by
  rw [←h.force₁ (-x) (neg_ne_zero.mpr hx)]
  simp only [profileC,turned,FourCycles.Perko.Chart.R,FourCycles.Perko.Chart.field,FourCycles.Poly.eval]
  field_simp

def west : Model w.profileC where
  w := w.A
  p := w.v
  q := -w.B
  s := -w.C
  k := h.k
  P := h.v
  Q := neg_lt_neg h.hB
  A := by simpa using h.hA
  W := h.posA
  root := by
    intro x hx
    rw [h.force₁ x hx.ne',h.R₁]
    unfold profileC; ring
  g := rfl

def east : Model (turned w.profileC) where
  w := w.v
  p := w.A
  q := w.C
  s := w.B
  k := h.k
  P := h.posA
  Q := h.hB
  A := (neg_neg_of_pos h.hC).trans h.v
  W := h.v
  root := by
    intro x hx
    rw [h.force₂ x hx.ne',h.R₂]
    unfold turned profileC; ring
  g := rfl

theorem below (hp : 0 ≤ w.phase) : Model.poly (turned w.profileC) (-w.C)<0 := by
  have hh := mul_pos h.hC (h.inner (h.after_gate hp)).1
  rw [h.tq] at hh
  rw [w.poly₂]
  unfold U₁ at hh
  unfold U₂
  linarith only [hh]

theorem above {x : ℝ} (hp : 0 ≤ w.phase) (hx : w.B < x) (hz : Model.poly w.profileC x=0) :
    Model.poly w.profileC w.B < 0 := by
  by_contra! hh
  have h₁ : w.k*(w.A-w.B) < w.B := by
    apply lt_of_mul_lt_mul_right (a:=w.B+w.v) _ (add_pos h.posB h.v).le
    unfold phase tilt₀ at hp
    unfold Model.poly profileC D at hh
    linarith only [hp,hh,mul_pos h.posB (add_pos h.hC h.v)]
  have h₂ : 0 < (2*w.k+1)*(x+w.B)-w.D := by
    unfold D
    linarith only [h₁,h.posB,mul_pos h.posK h.posB,mul_pos h.posK (sub_pos.mpr h.hB),
      mul_pos h.posK h.v,mul_pos (show 0 < 2*w.k+1 by linarith only [h.k]) (sub_pos.mpr hx)]
  unfold Model.poly profileC at hh hz
  linarith only [hh,hz,mul_pos h₂ (sub_pos.mpr hx)]

set_option linter.unusedSectionVars false in
theorem fixed (x : Plane) : vel w.f x=0 ↔ vel (w.row 1).base x=0 := by
  change x ∈ zeros w.f ↔ x ∈ zeros (w.row 1).base
  unfold f F FourRoots.Row.form; rw [Tilt.fixed]

theorem zn : vel w.f w.p=0 ∧ vel w.f w.q=0 ∧ vel w.f w.r=0 :=
  ⟨(h.fixed _).mpr h.one.marks.1.1,(h.fixed _).mpr h.one.marks.2.1.1,(h.fixed _).mpr h.one.marks.2.2.1.1⟩

end Roots
end Chambers.Trine.Data
