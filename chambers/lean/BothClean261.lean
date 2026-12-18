import ForcedRay261
import CleanMove261
import TestRaw261
import BinestRoll261
import FourCycles.DoublePositive

/-! The two-positive-root return comparison in the original chart. -/
open Set
noncomputable section
namespace Chambers.Tests
open FourCycles (DoubleParams)
open Chambers.Affine
open Chambers.Offset (Raw)
open Perturb (coefficients)
variable {p : Raw} {m : Plane}
namespace Both
variable (w : (chart p).BothRoots)

def matrix : Matrix2 := ((w.matrix.a,w.matrix.c),(w.matrix.b,w.matrix.d))

theorem mat (z : Plane) : act (matrix w) z+0=w.change.map z := rfl

theorem push : Pushes (matrix w) 0 (w.change.scale • p.make) (coefficients w.params.field) := by
  apply Binest.push_vel
  · simpa only [matrix,determinant,wedge,FourCycles.Perko.Mat.det,mul_comm] using w.det_nz
  intro z
  rw [add_zero,←field_eval,Perturb.field_coefficients,vel,smul_hom,act_scale]
  change w.params.field.eval (w.matrix.apply z) = w.change.scale • w.matrix.apply (vel p.make z)
  rw [←field_eval,spec]
  exact w.velocity z

theorem regular (hq : p.q<0 ∨ 1<p.q) (he : p.q≠ -1) : w.params.regular := by
  have h : 1 < w.s/w.r := (one_lt_div w.hr).mpr w.hrs
  exact ⟨h,by change p.q≠0;rcases hq with hq|hq <;> linarith,
    by change p.q≠1;rcases hq with hq|hq <;> linarith,he,w.P_ne⟩

theorem strong (ha : p.B^2+4*(1-p.q)*p.C < 0) :
    w.params.L < -1/(4*(1+2*w.params.q)^2) := by
  have hB : p.B ≠ 0 := w.B_ne
  have hP : 1+2*p.q ≠ 0 := w.P_ne
  have he : w.params.L - -1/(4*(1+2*w.params.q)^2) =
      (p.B^2+4*(1-p.q)*p.C)/(4*p.B^2) := by
    change (1-p.q)*(p.C/p.B^2)+p.q*(1+p.q)/(1+2*p.q)^2 - -1/(4*(1+2*p.q)^2) = _
    have hP' : 1+p.q*2 ≠ 0 := by rwa [mul_comm]
    field_simp;ring
  exact sub_neg.mp (he.trans_lt (div_neg_of_neg_of_pos ha (by positivity)))

include w in
theorem clean (hq : p.q<0 ∨ 1<p.q) (he : p.q≠ -1)
    (ha : p.B^2+4*(1-p.q)*p.C < 0) (hm : vel p.make m=0) (hy : 0<m.2)
    (ht : tr p.make m≠0) (hr : Robust p.make m) : Clean (field p.make) m := by
  have hs := (hr.scale w.change.nz).push (push w)
  rw [mat] at hs
  have hp := regular w hq he
  rw [←field_eval,spec] at hm
  rw [←field_trace,spec] at ht
  have ht' : w.params.field.trace (w.change.map m) ≠ 0 := by
    rw [w.trace]
    exact div_ne_zero ht (mul_ne_zero (neg_ne_zero.mpr w.B_ne) w.hr.ne')
  have hy' : 0<(w.change.map m).2 := by rw [w.ordinate];exact div_pos hy w.hr
  apply Clean.unscale w.change.nz
  apply Clean.unpush (push w)
  rw [mat,Perturb.field_coefficients]
  exact fun _ h _ _ h' => robust_strong hp hq (strong w ha) (w.change.equilibrium hm) hy' ht' hs h h'

end Both
end Chambers.Tests
