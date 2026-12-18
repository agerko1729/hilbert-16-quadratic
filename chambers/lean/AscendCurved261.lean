import AscendFullBox261
import AscendCurve261

/-! On the large-radius side the force divided by ordinate
decreases, and on the small-radius side the force is strictly
concave. Both tests hold on the closed profile region. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles Confinement
variable {p : Params} {b : Positive.Profile} {x y z : ℝ}

namespace LargerSide
variable (h : LargerSide p)
include h

theorem down : p.C<0 := by
  have hq := h.left
  have hk : 0<p.k := sub_pos.mpr h.right
  have he := h.theta
  have hu : 0<p.q*(1+p.q)/(p.k*(1+2*p.q)^2) := by positivity
  unfold Params.θ at he
  linarith only [he,hu]

theorem small_end (ha : p.A*(1+p.q)≤1-p.q) : remainder p p.A p.A<0 := by
  have hq := h.left
  have hk : 0<1-p.q := sub_pos.mpr h.right
  have hA := h.pos
  have hv : remainder p p.A p.A = p.θ -
      (1-p.q-p.q*p.A)*(1-p.q-p.A*(1+p.q))/((1-p.q)*(1+2*p.q)^2*p.A^2) := by
    unfold remainder c₁ c₂ Params.θ Params.k Params.t
    field_simp
    ring
  have h₁ : 0≤1-p.q-p.q*p.A := by linarith only [ha,hA]
  have h₂ := sub_nonneg.mpr ha
  rw [hv]
  exact sub_neg.mpr (lt_of_lt_of_le h.theta (by positivity))

theorem outer (he : z≠0) (h₀ : remainder p z z<0)
    (hx : z/x∈Ioc 0 1) (hy : z/y∈Ioc 0 1) : remainder p x y <0 := by
  have hv : x≠0 := by rintro rfl;simpa using hx.1
  have hw : y≠0 := by rintro rfl;simpa using hy.1
  let a := (z/x)^2*(z/y)
  let b := (z/y)+2*(z/x)-3
  have heq : remainder p x y = (1-a)*p.C + a*remainder p z z + a*b*c₂ p/z^4 := by
    unfold a b remainder
    field_simp
    ring
  have ha : 0<a := mul_pos (sq_pos_of_pos hx.1) hy.1
  have hb : b≤0 := by unfold b;linarith only [hx.2,hy.2]
  have hu : a ≤ 1 := (mul_le_of_le_one_left hy.1.le (by nlinarith only [hx.1,hx.2])).trans hy.2
  have hC : p.C<0 := h.down
  have hq := h.left
  have hd : 0≤c₂ p := by unfold c₂;positivity
  rw [heq]
  exact add_neg_of_neg_of_nonpos (add_neg_of_nonpos_of_neg
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) hC.le) (mul_neg_of_pos_of_neg ha h₀))
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos ha.le hb) hd) (by positivity))

theorem pos_neg (hr : p.A*(1+p.q)≤1-p.q) (hx : p.A≤x) (hy : p.A≤y) : remainder p x y<0 :=
  h.outer h.pos.ne' (h.small_end hr)
    ⟨div_pos h.pos (h.pos.trans_le hx),(div_le_one (h.pos.trans_le hx)).mpr hx⟩
    ⟨div_pos h.pos (h.pos.trans_le hy),(div_le_one (h.pos.trans_le hy)).mpr hy⟩

theorem positive (hb : p.A*(1+p.q)≤1-p.q) (hx : p.A<x) (hv : p.R x=0) (hw : 0≤p.R p.A) : slope p x<0 := by
  have hs := secant (p:=p) (h.pos.trans hx).ne' h.pos.ne'
  rw [hv] at hs
  have hj := mul_neg_of_pos_of_neg (sq_pos_of_neg (sub_neg.mpr hx)) (h.pos_neg hb hx.le le_rfl)
  exact neg_of_mul_pos_left (by linarith only [hs,hj,hw]) (sub_neg.mpr hx).le

theorem weak (hb : p.A*(1+p.q)≤1-p.q) (hv : p.R p.A=0) (hw : ∀ y∈Ioo 0 p.A, 0≤p.R y) : slope p p.A<0 := by
  have ha := h.pos
  have hc : ContinuousAt (remainder p p.A) p.A := by
    unfold remainder
    fun_prop (disch := positivity)
  obtain ⟨y,hy,he⟩ := ((show ∀ᶠ y in 𝓝[<] p.A, y∈Ioo 0 p.A from Ioo_mem_nhdsLT ha).and
    ((hc.eventually_mem (Iio_mem_nhds (h.small_end hb))).filter_mono nhdsWithin_le_nhds)).exists
  have hs := secant (p:=p) ha.ne' hy.1.ne'
  rw [hv] at hs
  have hj := mul_neg_of_pos_of_neg (sq_pos_of_neg (sub_neg.mpr hy.2)) he
  exact neg_of_mul_pos_left (by linarith only [hs,hj,hw y hy]) (sub_neg.mpr hy.2).le

theorem unique (hb : p.A*(1+p.q)≤1-p.q) (hx : p.A≤x) (hv : p.R x=0) (hd : slope p x≤0)
    (hy : p.A≤y) (hw : p.R y=0) (hg : slope p y≤0) : x=y := by
  have aux {u v : ℝ} (hu : p.A≤u) (hr : p.R u=0) (hh : slope p u≤0) (hw : u<v) :
      p.R v<0 := by
    have hs := secant (p:=p) (h.pos.trans_le hu).ne' (h.pos.trans_le (hu.trans hw.le)).ne'
    have hj := mul_neg_of_pos_of_neg (sq_pos_of_pos (sub_pos.mpr hw)) (h.pos_neg hb hu (hu.trans hw.le))
    linarith only [hs,hj,hr,mul_nonpos_of_nonpos_of_nonneg hh (sub_nonneg.mpr hw.le)]
  exact le_antisymm (le_of_not_gt (fun he => (aux hy hw hg he).ne hv))
    (le_of_not_gt (fun he => (aux hx hv hd he).ne hw))

end LargerSide

theorem decreasing {S : Set ℝ} (hc : Convex ℝ S) (hz : ∀ y∈S, y≠0)
    (hd : ∀ y∈S, y*slope p y<p.R y) : StrictAntiOn (fun y => p.R y/y) S := by
  have hv (y : ℝ) (hy : y∈S) := (slope_deriv p (hz y hy)).div (hasDerivAt_id y) (hz y hy)
  apply strictAntiOn_of_deriv_neg hc (fun y hy => (hv y hy).continuousAt.continuousWithinAt)
  intro y hy
  rw [(hv y (interior_subset hy)).deriv]
  simp only [id_eq,mul_one]
  exact div_neg_of_neg_of_pos (by linarith only [hd y (interior_subset hy)]) (sq_pos_of_ne_zero (hz y (interior_subset hy)))

namespace FullBox
variable (h : FullBox p b) (w : LargerSide p)
include h w

theorem neg_slope (hy : y≤ -1) : y*slope p y<p.R y :=
  curved h.toRepresents w.theta.le (by linarith) (curve_left w.pos w.left w.right h.right_bound.le hy)
theorem pos_slope (hr : 1-p.q≤p.A*(1+p.q)) (hy : p.A≤y) : y*slope p y<p.R y :=
  curved h.toRepresents w.theta.le (w.pos.trans_le hy).ne' (curve_right w.pos w.left w.right hr hy)
theorem lower_anti : StrictAntiOn (fun y => p.R y/y) (Iic (-1)) :=
  decreasing (convex_Iic _) (fun _ hy => ne_of_lt (lt_of_le_of_lt hy (by norm_num))) (fun _ hy => h.neg_slope w hy)
theorem upper_anti (hr : 1-p.q≤p.A*(1+p.q)) : StrictAntiOn (fun y => p.R y/y) (Ici p.A) :=
  decreasing (convex_Ici _) (fun _ hy => (w.pos.trans_le hy).ne') (fun _ hy => h.pos_slope w hr hy)

theorem negative (hx : x< -1) (hv : p.R x=0) : 0<slope p x := by
  have hu := h.neg_slope w hx.le
  rw [hv] at hu
  exact pos_of_mul_neg_right hu (by linarith)

theorem positive (hx : p.A≤x) (hv : p.R x=0) (hh : Soft p) : slope p x<0 := by
  rcases le_total (1-p.q) (p.A*(1+p.q)) with he|he
  · have hu := h.pos_slope w he hx
    rw [hv] at hu
    exact neg_of_mul_neg_right hu (w.pos.le.trans hx)
  rcases hx.eq_or_lt with rfl|hx
  · exact w.weak he hv hh
  exact w.positive he hx hv h.weak

theorem unique (hx : p.A≤x) (hv : p.R x=0) (hy : p.A≤y) (hw : p.R y=0) (hh : Soft p) : x=y := by
  rcases le_total (1-p.q) (p.A*(1+p.q)) with he|he
  · apply (h.upper_anti w he).injOn hx hy
    simp [hv,hw]
  exact w.unique he hx hv (h.positive w hx hv hh).le hy hw (h.positive w hy hw hh).le

end FullBox
end Chambers.Ascend
