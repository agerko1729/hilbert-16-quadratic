/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- Local copy of ChamberAffineSmall.lean from the manuscript archive.
   Only imports have been renamed. -/
/- The height and endpoint inequalities at the opposite affine collision. -/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
open Set
namespace ChamberAffineSmall
variable {r z x : ℝ}

def H (r z : ℝ) : ℝ := -z^2/2 + (1+r)*z - r*(1+r)*Real.log (1+z/r)
def P (r z : ℝ) : ℝ := z^2*(3*r/(1-2*r)+z)/(z+r)

theorem height_deriv (hr : 0 < r) (hz : -r < z) :
    HasDerivAt (H r) (z*(1-z)/(z+r)) z := by
  have hu : 0 < z+r := by linarith
  have hl : 0 < 1+z/r := by
    rw [show 1+z/r=(z+r)/r by field_simp; ring]
    positivity
  have v := hasDerivAt_id z
  have w := ((v.div_const r).const_add 1).log hl.ne'
  refine (((v.pow 2).neg.div_const 2).add (v.const_mul (1+r)) |>.sub
    (w.const_mul (r*(1+r)))).congr_deriv ?_
  simp only [id_eq, Nat.reduceSub, pow_one]
  rw [show 1+z/r=(z+r)/r by field_simp; ring]
  field_simp
  ring

theorem height_inc (hr : 0 < r) : StrictMonoOn (H r) (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun z hz => (height_deriv hr (by linarith [hz.1])).continuousAt.continuousWithinAt)
  rw [interior_Icc]
  intro z hz
  obtain ⟨h0,h1⟩ := hz
  rw [(height_deriv hr (by linarith)).deriv]
  positivity

theorem height_pos (hr : 0 < r) : 0 < H r 1 := by
  have h := height_inc hr (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_lt_one
  simpa only [show H r 0 = 0 by simp [H]] using h

-- Compare the logarithm with its rational lower bound at x = 1/r.
private def gap (x : ℝ) := Real.log (1+x) - x*(5*x+6)/(2*(1+x)*(3+x))

private theorem gap_deriv (hx : 0 ≤ x) :
    HasDerivAt gap (x^3/((1+x)^2*(3+x)^2)) x := by
  have v := hasDerivAt_id x
  have a := v.const_add 1
  have u := v.mul ((v.const_mul 5).add_const 6)
  have w := (a.const_mul 2).mul (v.const_add 3)
  have ha : 1+x ≠ 0 := by positivity
  have hw : 2*(1+x)*(3+x) ≠ 0 := by positivity
  refine ((a.log ha).sub (u.div w hw)).congr_deriv ?_
  simp only [id_eq, Pi.mul_apply]
  field_simp
  ring

theorem gain (hr : 0 < r) : 1+3*r < 1/(2*H r 1) := by
  have inc : StrictMonoOn gap (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
      (fun x hx => (gap_deriv hx).continuousAt.continuousWithinAt)
    rw [interior_Ici]
    intro x hx
    change 0 < x at hx
    rw [(gap_deriv hx.le).deriv]
    positivity
  have hv : 0 < 1/r := by positivity
  have hg : 0 < gap (1/r) := by
    simpa only [show gap 0 = 0 by simp [gap]] using inc (mem_Ici.mpr le_rfl) hv.le hv
  have he : 1-(1+3*r)*(2*H r 1) = (2*r*(1+r)*(1+3*r))*gap (1/r) := by
    unfold H gap
    field_simp
    ring
  have hh := height_pos hr
  apply (lt_div_iff₀ (by positivity)).mpr
  exact sub_pos.mp (he.symm ▸ (show 0 < (2*r*(1+r)*(1+3*r))*gap (1/r) by positivity))

-- Integrate the lower derivative 8*(1-z)/9 from 1/4 to 1.
theorem height_large (hr : 0 < r) (hr' : r ≤ 1/100) : 1/4 < H r 1 := by
  let V := fun z => H r z - 8*(z-z^2/2)/9
  have hd (z : ℝ) (hz : 0 ≤ z) : HasDerivAt V ((1-z)*(z-8*r)/(9*(z+r))) z := by
    have v := hasDerivAt_id z
    have h := height_deriv hr (show -r < z by linarith)
    refine (h.sub (((v.sub ((v.pow 2).div_const 2)).const_mul 8).div_const 9)).congr_deriv ?_
    simp only [id_eq, Nat.reduceSub, pow_one]
    field_simp
    ring
  have inc : StrictMonoOn V (Icc (1/4) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun z hz => (hd z (by linarith [hz.1])).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    rintro z ⟨h0,h1⟩
    have hu : 0 < z := by linarith
    have hv : 0 < z-8*r := by linarith
    rw [(hd z hu.le).deriv]
    positivity
  have h : V (1/4) < V 1 := inc (by norm_num) (by norm_num) (by norm_num)
  have h' : H r 0 < H r (1/4) := height_inc hr (by norm_num) (by norm_num) (by norm_num)
  rw [show H r 0 = 0 by simp [H]] at h'
  dsimp only [V] at h
  linarith

-- At saddle height the negative branch is exponentially close to its pole.
theorem near_pole {l : ℝ} (hr : 0 < r) (hr' : r ≤ 1/100)
    (hl : -1 < l) (hl' : l < 0) (h : H r (r*l) = H r 1) :
    1+l < 375000*r^5 := by
  have hu : 0 < 1+l := by linarith
  have hh := height_large hr hr'
  rw [← h, H, show r*l/r=l by field_simp] at hh
  have hy : (1+r)*(r*l) < 0 := mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg hr hl')
  have ha : 1/4 < r*(1+r)*(-Real.log (1+l)) := by nlinarith only [hh,hy,sq_nonneg (r*l)]
  have hs : 0 < 1/(5*r) := by positivity
  have hb : 1/(5*r) < -Real.log (1+l) := by
    apply lt_of_mul_lt_mul_left (a := r*(1+r)) _ (by positivity)
    calc
      _ = (1+r)/5 := by field_simp
      _ < 1/4 := by linarith
      _ < _ := ha
  have he := Real.exp_lt_exp.mpr hb
  rw [Real.exp_neg, Real.exp_log hu] at he
  have hf := Real.pow_div_factorial_le_exp (1/(5*r)) hs.le 5
  have hg : 1/(375000*r^5) < 1/(1+l) := by
    rw [one_div (1+l)]
    apply lt_of_le_of_lt _ he
    convert hf using 1
    norm_num
    field_simp
    ring
  exact (one_div_lt_one_div (by positivity) hu).mp hg

theorem pressure_large {l : ℝ} (hr : 0 < r) (hr' : r ≤ 1/100)
    (hl : -1 < l) (hl' : l < 0) (h : H r (r*l) = H r 1) :
    1/(750000*r^3) < P r (r*l) := by
  have hp := near_pole hr hr' hl hl' h
  have hu : 0 < 1+l := by linarith
  have hw : 0 < 1-2*r := by linarith
  have ht : 0 < r*l+r := by nlinarith only [mul_pos hr hu]
  have h5 : r^5 ≤ (1/100 : ℝ)^5 := pow_le_pow_left₀ hr.le hr' _
  have hs : l < -(1/2) := by linarith
  have hs2 : 1/4 < l^2 := by nlinarith
  have hd : 3 ≤ 3/(1-2*r) := (le_div_iff₀ hw).mpr (by linarith)
  have ha : 2 < 3/(1-2*r)+l := by linarith
  have he : P r (r*l) = (r^2*l^2*(3/(1-2*r)+l))/(1+l) := by
    unfold P
    apply (div_eq_div_iff ht.ne' hu.ne').mpr
    ring
  rw [he]
  apply (lt_div_iff₀ hu).mpr
  calc
    _ < 1/(750000*r^3) * (375000*r^5) := mul_lt_mul_of_pos_left hp (by positivity)
    _ = r^2*(1/4)*2 := by field_simp; ring
    _ < r^2*l^2*2 := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hs2 (by positivity)) (by norm_num)
    _ < _ := mul_lt_mul_of_pos_left ha (by positivity)

theorem saddle {l : ℝ} (hr : 0 < r) (hr' : r ≤ 1/100)
    (hl : -1 < l) (hl' : l < 0) (h : H r (r*l) = H r 1) :
    4/3 < P r (r*l) ∧ P r 1 < 4/3 := by
  have hw : 0 < 1-2*r := by linarith
  have h3 : r^3 ≤ (1/100 : ℝ)^3 := pow_le_pow_left₀ hr.le hr' _
  constructor
  · refine lt_of_le_of_lt ?_ (pressure_large hr hr' hl hl' h)
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  have hr2 : 1-r*2 ≠ 0 := by linarith
  rw [show P r 1 = 1/(1-2*r) by unfold P; field_simp; ring]
  exact (div_lt_iff₀ hw).mpr (by linarith)

end ChamberAffineSmall
