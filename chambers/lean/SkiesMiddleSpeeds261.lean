import SkiesMiddlePlatform261

/-! The trace-zero saddle section in reciprocal ordinates.
After the square-root speed change the damping decreases. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Stretch
open Chambers.Affine Chart Wheel Trine
variable {w z : Data} {X U : ℝ}
def point (w : Data) (X U : ℝ) : Plane := (U-X+w.C,1/X-1/w.C)
def G (w : Data) (X : ℝ) := (w.B-X)/X
def D (w : Data) (X : ℝ) := (2*w.k+1)*X+(w.k+1)*w.B-w.k*(w.A+w.C-w.v)
def T (w : Data) (X : ℝ) := G w X*D w X
def S (w : Data) (X : ℝ) := w.k*(w.B-X)*(X-w.C)*(X+w.v)/X^2
def V (w : Data) (X U : ℝ) : ℝ := (w.A-X)*S w X+(T w X+X)*U+w.k*U^2
def factor (w z : Data) (X : ℝ) := Real.sqrt ((z.A-X)/(w.A-X))
def Z (w : Data) (q : Plane) := 1/max (q.2+1/w.C) (1/w.B)
def speed (w : Data) (q : Plane) := q.1-w.C+Z w q
def forward (w z : Data) (q : Plane) : Plane :=
  (factor w z (Z w q)*speed w q-Z w q+w.C,q.2)
def back (w z : Data) (q : Plane) : Plane :=
  (speed w q/factor w z (Z w q)-Z w q+w.C,q.2)
def adjust (w z : Data) (X U:ℝ) := T z X-factor w z X*T w X+X*(factor w z X^2-1)/(2*(w.A-X)*factor w z X)*U

theorem point_add (w : Data) (X U : ℝ) : point w X U+w.q=(U-X,1/X) := by
  rw [Data.zenith];ext <;> unfold point <;> dsimp <;> ring
theorem formula (h : w.Roots) (he : tr w.f w.s=0) (hx : X≠0) :
    vel (core w) (point w X U)=(V w X U,U/X) := by
  rw [core_vel h,point_add]
  have ht := at_seat h
  rw [he,mul_zero] at ht
  have hh : w.f 6=1 := w.param 1
  have hv := h.R₁ X
  unfold Gain.R at hv
  rw [hh,h.k_id,h.grad,h.shear] at hv
  obtain ⟨a,b,c,d,e⟩ := h.chart.1
  apply Prod.ext
  · unfold vel hom V S T G D
    simp only [h.k_id,h.grad,h.shear]
    unfold Data.U₁ Data.m Data.N Data.D at *
    field_simp
    linear_combination hv-X*U*ht
  unfold vel hom
  simp only [a,b,c,d,e,hh]
  field_simp;ring

structure Wide (w z : Data) : Prop extends Common z w where
  early : w.Roots
  late : z.Roots
  old : tr w.f w.s=0
  new : tr z.f z.s=0
  bigger : w.A≤z.A

namespace Wide
variable (h : Wide w z)
include h
theorem base (hx : X≤w.B) : 0<w.A-X := sub_pos.mpr (hx.trans_lt h.early.hA)
theorem square (hx : X≤w.B) : factor w z X^2*(w.A-X)=z.A-X := by
  rw [factor,Real.sq_sqrt,div_mul_cancel₀ _ (h.base hx).ne']
  exact div_nonneg (sub_nonneg.mpr (hx.trans (h.early.hA.le.trans h.bigger))) (h.base hx).le
theorem stretch (hx : X≤w.B) : 1≤factor w z X := by
  have hh : 1≤(z.A-X)/(w.A-X) := (le_div_iff₀ (h.base hx)).mpr (by rw [one_mul];exact sub_le_sub_right h.bigger _)
  simpa only [Real.sqrt_one,factor] using Real.sqrt_le_sqrt hh
theorem pos (hx : X≤w.B) : 0<factor w z X := zero_lt_one.trans_le (h.stretch hx)
theorem force : S z X=S w X := by unfold S;rw [h.C,h.k,h.v,h.B]
theorem rate : T z X=T w X-G w X*w.k*(z.A-w.A) := by
  unfold T G D;rw [h.k,h.C,h.v,h.B];ring
theorem enough (hx : 0<X) (hB : X≤w.B) : (factor w z X-1)*(w.B-X)≤factor w z X*T w X-T z X := by
  let r := factor w z X
  have hg : 0≤G w X := div_nonneg (sub_nonneg.mpr hB) hx.le
  have hr : 0≤r-1 := sub_nonneg.mpr (h.stretch hB)
  have hd : X≤D w X+w.k*(r+1)*(w.A-X) := by
    unfold D
    linarith only [mul_nonneg (mul_nonneg h.early.posK.le hr) (h.base hB).le,
      mul_pos h.early.posK (sub_pos.mpr (h.early.hB.trans h.early.hA)),
      mul_pos h.early.posK h.early.v,mul_pos (add_pos h.early.posK zero_lt_one) h.early.posB]
  have he : G w X*X=w.B-X := div_mul_cancel₀ _ hx.ne'
  rw [h.rate,←he,T]
  change (r-1)*(G w X*X)≤r*(G w X*D w X)-(G w X*D w X-G w X*w.k*(z.A-w.A))
  have hs : r^2*(w.A-X)=z.A-X := h.square hB
  linarith only [congrArg (G w X*w.k*·) hs,mul_le_mul_of_nonneg_left hd (mul_nonneg hr hg)]
theorem damping (hx : 0<X) (hB : X≤w.B) (hU : U≤G w X*(w.A-X)) : adjust w z X U≤0 := by
  let r := factor w z X
  have hr : 1≤r := h.stretch hB
  have hd := mul_pos (mul_pos (show (0:ℝ)<2 from two_pos) (h.base hB)) (h.pos hB)
  have hv : 0≤r^2-1 := by nlinarith only [hr]
  have ht : X*(r^2-1)/(2*(w.A-X)*r)*U≤(r-1)*(w.B-X) := by
    calc
      _ ≤ X*(r^2-1)/(2*(w.A-X)*r)*(G w X*(w.A-X)) :=
        mul_le_mul_of_nonneg_left hU (div_nonneg (mul_nonneg hx.le hv) hd.le)
      _ = (r^2-1)*(w.B-X)/(2*r) := by unfold G;field_simp [(h.base hB).ne',ne_of_gt (zero_lt_one.trans_le hr)]
      _ ≤ _ := (div_le_iff₀ (mul_pos two_pos (zero_lt_one.trans_le hr))).mpr
        (by linarith only [mul_nonneg (sq_nonneg (r-1)) (sub_nonneg.mpr hB)])
  unfold adjust
  dsimp only [r] at ht
  linarith only [ht,h.enough hx hB]
end Wide
end Chambers.Skies.Median.Stretch