import DuplexScale261

/-! Each negative-first branch is upward closed in the
appropriate scale coordinate. -/
open Set
noncomputable section
namespace Chambers.Twin.Branch
variable {A m r u t : ℝ}

theorem Range.rising (w : Range A m r u) (hr : 0<r) (ht : u≤t) :
    Range (A+t-u) m r t := by
  have hs := w.first
  unfold sign L at hs
  have hu := (zero_lt_one.trans w.width).trans w.scale
  have he : u-3*A+4*m*r<0 := by
    rcases le_or_gt 0 (1+u-A+2*m*r) with hc|hc
    · have hb : (2*u-3*A+4*m*r)*(r*u)<0 := by linarith only [hs,mul_nonneg w.other.le hc]
      linarith only [hu,neg_of_mul_neg_left hb (mul_pos hr hu).le]
    linarith only [w.width,hu,hc]
  refine ⟨by linarith only [ht,w.width],by linarith only [w.scale],w.roots.trans_le ht,w.other,?_⟩
  unfold sign L
  have hc : (u-3*A+4*m*r)-(t-u) ≤ 0 := by linarith only [ht,he]
  linarith only [hs,mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hr.le (sub_nonneg.mpr ht)) hc]

theorem Range.growing (w : Range A m r u) (hr : r<0) (ht : u≤t) :
    Range A m r t := by
  have hu : 1<u := w.width.trans w.scale
  have hA := zero_lt_one.trans w.width
  have hm : 0<m := by linarith only [hr,w.other]
  have hs := w.first
  unfold sign L at hs
  have hk : 2*m+r+2*r*u<0 := by
    by_contra! he
    have hv : 1<A*u := by nlinarith only [w.width,hu,mul_pos (sub_pos.mpr w.width) (sub_pos.mpr hu)]
    have hq : 0≤1+2*m*r+(1+2*u)*r^2 := by
      nlinarith only [sq_nonneg (1+m*r),
        mul_nonneg (show 0≤1+2*u-m^2 by linarith only [w.roots,hu]) (sq_nonneg r)]
    linarith only [hs,mul_nonneg he (sub_nonneg.mpr w.scale.le),mul_nonneg hm.le hq,
      mul_neg_of_pos_of_neg (sub_pos.mpr hv) hr]
  let V := u-A+2*m*r
  have hb : (2*m+r+2*r*u)*V < A*r*u := by unfold V;linarith only [hs,w.other]
  have hR := mul_neg_of_pos_of_neg hA hr
  have hV : 0<V := pos_of_mul_neg_right (hb.trans (mul_neg_of_neg_of_pos hR (zero_lt_one.trans hu))) hk.le
  have he : V≤u := by unfold V;linarith only [hA,mul_neg_of_pos_of_neg hm hr]
  have hj : 2*m+r+2*r*u<A*r := lt_of_mul_lt_mul_right (hb.trans_le (mul_le_mul_of_nonpos_left he hR.le)) hV.le
  have hh : 2*m+r+2*r*t+2*r*V-A*r≤0 := by
    linarith only [hj,mul_neg_of_neg_of_pos hr hV,mul_le_mul_of_nonpos_left ht hr.le]
  refine ⟨w.width,w.scale.trans_le ht,w.roots.trans_le ht,w.other,?_⟩
  unfold V at hh
  unfold sign L
  linarith only [hs,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht) hh]

abbrev Base := ℝ × ℝ × ℝ
def width (z : Base) (u : ℝ) := if 0<z.2.2 then u-z.1 else 1+z.1
def shade (z : Base) (u : ℝ) := sign (width z u) z.2.1 z.2.2 u
def range (z : Base) (u : ℝ) := Range (width z u) z.2.1 z.2.2 u
def valid (z : Base) := 0<z.1 ∧ 0<2*z.2.1+z.2.2 ∧ z.2.2≠0
def roof (z : Base) := 2+z.1+z.2.1^2+(|shade z 0|+|shade z 1|+1)/|z.2.2|

theorem lifted {z : Base} (hw : range z u) (ht : u≤t) : range z t := by
  unfold range width at *
  by_cases h : 0<z.2.2
  · simp only [ite_eq_left h] at hw ⊢
    convert hw.rising h ht using 1;ring
  simp only [ite_eq_right h] at hw ⊢
  exact hw.growing (lt_of_le_of_ne (le_of_not_gt h) hw.skew) ht

theorem ceiling {z : Base} (h : valid z) : range z (roof z) := by
  have ha := abs_pos.mpr h.2.2
  let u := roof z
  have hv : 0<(|shade z 0|+|shade z 1|+1)/|z.2.2| := by positivity
  have h₁ : 1+z.1<u := by unfold u roof;linarith only [hv,sq_nonneg z.2.1]
  have h₂ : z.2.1^2<u := by unfold u roof;linarith only [hv,h.1]
  have h₃ : 1<u := by linarith only [h.1,h₁]
  have hh : |shade z 0|+|shade z 1|<(u-1)*|z.2.2| := by
    have he : (|shade z 0|+|shade z 1|+1)/|z.2.2| < u-1 := by
      unfold u roof;linarith only [h.1,sq_nonneg z.2.1]
    linarith only [(div_lt_iff₀ ha).mp he]
  have hp : shade z u ≤ u*shade z 1-(u-1)*shade z 0-u*(u-1)*|z.2.2| := by
    unfold shade sign L width
    rcases lt_or_gt_of_ne h.2.2 with hr|hr
    · simp only [ite_eq_right hr.not_gt,abs_of_neg hr]
      linarith only [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (zero_lt_one.trans h₃).le (sub_nonneg.mpr h₃.le)) hr.le]
    simp only [ite_eq_left hr,abs_of_pos hr]
    exact le_of_eq (by ring)
  have hf : shade z u<0 := by
    linarith only [hp,mul_lt_mul_of_pos_left hh (zero_lt_one.trans h₃),abs_nonneg (shade z 0),
      mul_le_mul_of_nonneg_left (neg_le_abs (shade z 0)) (sub_nonneg.mpr h₃.le),
      mul_le_mul_of_nonneg_left (le_abs_self (shade z 1)) (zero_lt_one.trans h₃).le]
  change range z u
  refine ⟨?_,?_,h₂,h.2.1,hf⟩ <;> unfold width <;> split <;> linarith only [h.1,h₁]
end Chambers.Twin.Branch