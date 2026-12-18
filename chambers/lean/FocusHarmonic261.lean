import FocusSlice261
import DualFocus261

/-! The harmonic exceptional locus and access to the coordinates
on the complementary part of the first focal vanishing locus. -/
noncomputable section
namespace FourCycles.Focus.General

def harmonic (x y a b : ℝ) : Quad := ⟨x,a,-x,y,b,-y⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem harmonic_six (x y a b : ℝ) : D6 (harmonic x y a b) = 0 := by
  simp [D6,mean6,coeff,J5,solve5,J4,solve4,J3,solve3,c2,harmonic]
  ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 12000 in
theorem harmonic_eight (x y a b : ℝ) : D8 (harmonic x y a b) = 0 := by
  apply mul_left_cancel₀ (show (128:ℝ) ≠ 0 by norm_num)
  rw [contraction]
  simp [dot,Finset.sum_range_succ,row5,row6,row7,row8,dual6,dual7,dual,coeff,J5,solve5,J4,solve4,J3,solve3,c2,harmonic]
  ring

variable {C : Quad}

theorem nonharmonic (hn : D6 C ≠ 0 ∨ D8 C ≠ 0) : C.p+C.r ≠ 0 ∨ C.u+C.w ≠ 0 := by
  by_contra! he
  have hh : C = harmonic C.p C.u C.q C.v := by
    rcases C with ⟨p,q,r,u,v,w⟩
    change p+r=0 ∧ u+w=0 at he
    have hr : r = -p := by linarith [he.1]
    have hw : w = -u := by linarith [he.2]
    rw [hr,hw]; rfl
  rw [hh,harmonic_six,harmonic_eight] at hn
  simp at hn

theorem slice_spec {h : ℝ} (ha : C.q+2*C.w = h*(C.u+C.w))
    (hb : C.v+2*C.p = h*(C.p+C.r)) :
    C = slice (C.p-C.r-C.v) (C.u-C.w+C.q) (C.p+C.r) (C.u+C.w) h := by
  have hx : (C.p-C.r-C.v + (1+h)*(C.p+C.r))/4 = C.p := by linear_combination -hb/4
  have hy : (-(C.u-C.w+C.q) + (1+h)*(C.u+C.w))/4 = C.w := by linear_combination -ha/4
  simp only [slice,hx,hy,←ha,←hb,add_sub_cancel_right,add_sub_cancel_left]

theorem on_slice (hz : D4 C = 0) (hn : C.p+C.r ≠ 0 ∨ C.u+C.w ≠ 0) :
    ∃ h, C = slice (C.p-C.r-C.v) (C.u-C.w+C.q) (C.p+C.r) (C.u+C.w) h := by
  have he : (C.q+2*C.w)*(C.p+C.r) = (C.v+2*C.p)*(C.u+C.w) := by
    rw [D4_formula] at hz
    linear_combination 8*hz
  rcases hn with hx|hy
  · refine ⟨(C.v+2*C.p)/(C.p+C.r),slice_spec ?_ (div_mul_cancel₀ _ hx).symm⟩
    rw [div_mul_eq_mul_div,←he,mul_div_cancel_right₀ _ hx]
  refine ⟨(C.q+2*C.w)/(C.u+C.w),slice_spec (div_mul_cancel₀ _ hy).symm ?_⟩
  rw [div_mul_eq_mul_div,he,mul_div_cancel_right₀ _ hy]

end FourCycles.Focus.General
