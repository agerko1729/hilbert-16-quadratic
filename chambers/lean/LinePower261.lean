import LineGraph261

/-! The normalized invariant line chart has damping 1-y.
At equal height the polynomial part of the force cancels. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Line
open FourCycles (DoubleParams)
variable {p : DoubleParams} {y : ℝ}

structure Shape (p : DoubleParams) : Prop where
  zero : p.K = 0
  q : p.q ≠ 0
  k : p.k ≠ 0
  c : p.C ≠ 0

def P (p : DoubleParams) (y : ℝ) := p.S y / y
def G (p : DoubleParams) := -p.C*p.k
def E (p : DoubleParams) := -p.C-p.e+p.C*p.k/p.q
def J (p : DoubleParams) := -(p.C+p.e+p.j)
def H (p : DoubleParams) (y : ℝ) := p.F y - p.F 1
def A (p : DoubleParams) (y : ℝ) := E p + J p / (y-1)
def slope (p : DoubleParams) (y : ℝ) := G p - (p.q/(y-1))*A p y - y * J p / (y-1)^3

theorem Ppos (p : DoubleParams) (hy : 0 < y) : 0 < P p y := div_pos (p.S_pos hy) hy

theorem Pd (p : DoubleParams) (hy : 0 < y) : HasDerivAt (P p) (-p.q*P p y/y) y := by
  apply ((p.S_deriv hy).div (hasDerivAt_id' y) hy.ne').congr_deriv
  unfold P FourCycles.DoubleParams.k; field_simp; ring

namespace Shape
variable (h : Shape p)
include h

theorem R (y : ℝ) : p.R y = p.C*y^2+p.e*y+p.j := by
  simp [DoubleParams.R,FourCycles.Perko.Chart.R,DoubleParams.chart,h.zero,
    FourCycles.Perko.Chart.field,FourCycles.Poly.eval]

theorem F (hy : 0 < y) : p.F y = P p y * (y/p.k+1/p.q) := by
  simp only [DoubleParams.F,h.zero,zero_div,add_zero,sub_zero,P]
  field_simp

theorem Fd (hy : 0 < y) : p.Fd y = (y-1) * P p y / y := by
  simp only [DoubleParams.Fd,DoubleParams.A,h.zero,sub_zero,P]
  field_simp

theorem Hderiv (hy : 0 < y) : HasDerivAt (H p) (p.Fd y) y := by
  have hz : H p =ᶠ[𝓝 y] fun t => P p t * (t/p.k+1/p.q) - p.F 1 := by
    filter_upwards [eventually_gt_nhds hy] with z hz
    rw [H,h.F hz]
  apply HasDerivAt.congr_of_eventuallyEq _ hz
  apply (((Pd _ hy).mul (((hasDerivAt_id' y).div_const _).add_const _)).sub_const _).congr_deriv
  rw [h.Fd hy]
  field_simp [h.q,h.k]
  unfold DoubleParams.k; ring

theorem D (hy : 0 < y) (hn : y ≠ 1) : -p.D y = -P p y * p.R y / (y-1) := by
  unfold DoubleParams.D DoubleParams.N DoubleParams.A P
  rw [h.zero]
  field_simp
  ring

theorem profile (hy : 0 < y) (hn : y ≠ 1) : -p.D y = G p * p.F y + P p y * A p y := by
  rw [h.D hy hn,h.F hy,h.R]
  unfold G A E J
  field_simp [h.q,h.k]
  ring

theorem sign (hy : 0 < y) : 0 < p.Fd y ↔ 1 < y := by
  rw [h.Fd hy,div_pos_iff_of_pos_right hy,mul_pos_iff_of_pos_right (Ppos _ hy),sub_pos]

theorem neg (hy : 0 < y) : p.Fd y < 0 ↔ y < 1 := by
  rw [h.Fd hy,div_lt_iff₀ hy,zero_mul,←zero_mul (P p y),mul_lt_mul_iff_left₀ (Ppos _ hy),sub_neg]

theorem curve (hy : 0 < y) (hn : y ≠ 1) :
    HasDerivAt (fun x => -p.D x) (p.Fd y * slope p y) y := by
  have hz : (fun x => -p.D x) =ᶠ[𝓝 y]
      fun t => G p*(H p t+p.F 1) + P p t*(E p+J p/(t-1)) := by
    filter_upwards [eventually_gt_nhds hy,eventually_ne_nhds hn] with z h₁ h₂
    rw [h.profile h₁ h₂,H,sub_add_cancel,A]
  have hd := ((h.Hderiv hy).add_const (p.F 1)).const_mul (G p)
  have ht := ((hasDerivAt_const y (J p)).div ((hasDerivAt_id' y).sub_const 1)
    (sub_ne_zero.mpr hn)).const_add (E p)
  apply HasDerivAt.congr_of_eventuallyEq _ hz
  apply (hd.add ((Pd _ hy).mul ht)).congr_deriv
  rw [h.Fd hy]
  unfold slope A
  simp only [Pi.div_apply]
  field_simp
  ring

end Shape
end Chambers.Line
