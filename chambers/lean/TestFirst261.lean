import TestModal261
import TestFree261
open Set
noncomputable section
namespace Chambers.Tests
open Chambers.Affine
open Chambers.Offset (Raw)
open FourCycles.Focus.General (D4_formula)
variable {p : Raw} {m n : Plane}

theorem right_trace (p : Raw) (m : Plane) : tr (right p).make (X m) = -tr p.make m := by
  simp [tr,Raw.make,right,X]; ring
theorem right_det (p : Raw) (m : Plane) : det (right p).make (X m) = det p.make m := by
  simp [det,Raw.make,right,X]; ring

theorem right_first (ht : tr p.make m=0) (hd : 0<det p.make m) (hy : m.2 ≠ 0) :
    Hopf.first (right p).make (X m) = -Hopf.first p.make m := by
  have ha : tr (right p).make (X m) = 0 := by simp [right_trace,ht]
  have hb : 0<det (right p).make (X m) := by rwa [right_det]
  rw [Hopf.first,Hopf.first,modal ha hb (by simpa [X] using hy),modal ht hd hy,D4_formula,D4_formula]
  simp only [model,right_det]
  simp only [right,X,neg_div]; ring

theorem down_trace (p : Raw) (m : Plane) : tr (down p).make (Y m) = tr p.make m := by
  simp [tr,Raw.make,down,Y]
theorem down_det (p : Raw) (m : Plane) : det (down p).make (Y m) = det p.make m := by
  simp [det,Raw.make,down,Y]; ring

theorem down_first (ht : tr p.make m=0) (hd : 0<det p.make m) (hy : m.2 ≠ 0) :
    Hopf.first (down p).make (Y m) = Hopf.first p.make m := by
  have ha : tr (down p).make (Y m) = 0 := by simp [down_trace,ht]
  have hb : 0<det (down p).make (Y m) := by rwa [down_det]
  rw [Hopf.first,Hopf.first,modal ha hb (by simpa [Y] using hy),modal ht hd hy,D4_formula,D4_formula]
  simp only [model,down_det]
  simp only [down,Y,neg_div,div_neg]; ring

namespace Dual
theorem neg (h : cone p) : direction p<0 := by
  rcases h.2 with ⟨hq,hb,_⟩|⟨hq,_,_,hb,_⟩
  · simpa [direction,hq] using hb
  simpa [direction,hq.not_gt] using hb

theorem top_first (h : Dual p m n) (ht : tr p.make m=0) :
    direction p * Hopf.first p.make m < 0 := by
  rcases h.cones with h₁|h₁
  · exact mul_neg_of_neg_of_pos (neg h₁) (positive h₁ h.top.zero h.hi ht h.top.det)
  have e : direction (right p) = -direction p := by
    by_cases hq : p.q<0 <;> simp [direction,right,hq]
  have ha := h.mirror
  have hu := mul_neg_of_neg_of_pos (neg h₁)
    (positive h₁ ha.top.zero ha.hi (by rw [right_trace,ht,neg_zero]) ha.top.det)
  rwa [right_first ht h.top.det h.hi.ne',e,neg_mul_neg] at hu

theorem bottom_first (h : Dual p m n) (ht : tr p.make n=0) :
    0 < direction p * Hopf.first p.make n := by
  have e : direction (down p) = -direction p := by
    by_cases hq : p.q<0 <;> simp [direction,down,hq]
  have hu := h.lower.top_first ((down_trace p n).trans ht)
  rwa [e,down_first ht h.bottom.det h.lo.ne,neg_mul,neg_lt_zero] at hu

end Dual
end Chambers.Tests
