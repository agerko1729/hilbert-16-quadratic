import AscendBox261
import FourCycles.LimitEquilibrium

/-! A quadratic remainder identity gives strict concavity beyond
either damping root in the one-direction chart. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles Confinement
variable {p : Params} {x y z : ℝ}

def remainder (p : Params) (x y : ℝ) :=
    p.C + (c₁ p + (1/y + 2/x)*c₂ p)/(x^2*y)

theorem secant (hx : x≠0) (hy : y≠0) :
    p.R y-p.R x - slope p x*(y-x)=(y-x)^2*remainder p x y := by
  rw [p.R_expand hx,p.R_expand hy]
  unfold Confinement.slope remainder c₁ c₂
  field_simp
  ring

structure OneSide (p : Params) : Prop where
  pos : 0<p.A
  left : 0<p.q
  right : p.q<1
  contrast : 1+4*p.k*p.C<0

namespace OneSide
variable (h : OneSide p)
include h

theorem hp : p.saddleRange := p.saddleRange_of_positive h.pos h.left h.right
theorem base_neg (u : ℝ) : p.C+u-p.k*u^2<0 := by
  have hk : 0<p.k := sub_pos.mpr h.right
  apply neg_of_mul_neg_right _ (show 0≤4*p.k by positivity)
  nlinarith only [h.contrast,sq_nonneg (2*p.k*u-1)]

theorem ends : remainder p p.A p.A<0 ∧ remainder p (-1) (-1)<0 := by
  have ht := h.hp.2.2.2
  have ha := h.pos.ne'
  have hv : remainder p p.A p.A=p.C+p.t/p.A-p.k*(p.t/p.A)^2 := by
    unfold remainder c₁ c₂ Params.k Params.t
    field_simp
    ring
  have hw : remainder p (-1) (-1)=p.C+p.A*p.t-p.k*(p.A*p.t)^2 := by
    unfold remainder c₁ c₂ Params.k Params.t
    field_simp
    ring
  rw [hv,hw]
  exact ⟨h.base_neg _,h.base_neg _⟩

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
  have hC : p.C<0 := by simpa using h.base_neg 0
  have hq := h.left
  have hd : 0≤c₂ p := by unfold c₂;positivity
  rw [heq]
  exact add_neg_of_neg_of_nonpos (add_neg_of_nonpos_of_neg
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) hC.le) (mul_neg_of_pos_of_neg ha h₀))
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos ha.le hb) hd) (by positivity))

theorem pos_neg (hx : p.A≤x) (hy : p.A≤y) : remainder p x y<0 :=
  h.outer h.pos.ne' h.ends.1
    ⟨div_pos h.pos (h.pos.trans_le hx),(div_le_one (h.pos.trans_le hx)).mpr hx⟩
    ⟨div_pos h.pos (h.pos.trans_le hy),(div_le_one (h.pos.trans_le hy)).mpr hy⟩

theorem negative (hx : x< -1) (hv : p.R x=0) (hw : 0≤p.R (-1)) : 0<slope p x := by
  have he : x<0 := by linarith
  have hr := h.outer (z:= -1) (x:=x) (y:= -1) (by norm_num) h.ends.2
    ⟨div_pos_of_neg_of_neg (by norm_num) he,(div_le_iff_of_neg he).mpr (by linarith)⟩ (by norm_num)
  have hs := secant (p:=p) he.ne (show (-1:ℝ)≠0 by norm_num)
  rw [hv] at hs
  have hj := mul_neg_of_pos_of_neg (sq_pos_of_pos (sub_pos.mpr hx)) hr
  exact pos_of_mul_pos_left (by linarith only [hs,hj,hw]) (sub_pos.mpr hx).le

theorem positive (hx : p.A<x) (hv : p.R x=0) (hw : 0≤p.R p.A) : slope p x<0 := by
  have hs := secant (p:=p) (h.pos.trans hx).ne' h.pos.ne'
  rw [hv] at hs
  have hj := mul_neg_of_pos_of_neg (sq_pos_of_neg (sub_neg.mpr hx)) (h.pos_neg hx.le le_rfl)
  exact neg_of_mul_pos_left (by linarith only [hs,hj,hw]) (sub_neg.mpr hx).le

theorem weak (hv : p.R p.A=0) (hw : ∀ y∈Ioo 0 p.A, 0≤p.R y) : slope p p.A<0 := by
  have ha := h.pos
  have hc : ContinuousAt (remainder p p.A) p.A := by
    unfold remainder
    fun_prop (disch := positivity)
  obtain ⟨y,hy,he⟩ := ((show ∀ᶠ y in 𝓝[<] p.A, y∈Ioo 0 p.A from Ioo_mem_nhdsLT ha).and
    ((hc.eventually_mem (Iio_mem_nhds h.ends.1)).filter_mono nhdsWithin_le_nhds)).exists
  have hs := secant (p:=p) ha.ne' hy.1.ne'
  rw [hv] at hs
  have hj := mul_neg_of_pos_of_neg (sq_pos_of_neg (sub_neg.mpr hy.2)) he
  exact neg_of_mul_pos_left (by linarith only [hs,hj,hw y hy]) (sub_neg.mpr hy.2).le

theorem unique (hx : p.A≤x) (hv : p.R x=0) (hd : slope p x≤0)
    (hy : p.A≤y) (hw : p.R y=0) (hg : slope p y≤0) : x=y := by
  have aux {u v : ℝ} (hu : p.A≤u) (hr : p.R u=0) (hh : slope p u≤0) (hw : u<v) :
      p.R v<0 := by
    have hs := secant (p:=p) (h.pos.trans_le hu).ne' (h.pos.trans_le (hu.trans hw.le)).ne'
    have hj := mul_neg_of_pos_of_neg (sq_pos_of_pos (sub_pos.mpr hw)) (h.pos_neg hu (hu.trans hw.le))
    linarith only [hs,hj,hr,mul_nonpos_of_nonpos_of_nonneg hh (sub_nonneg.mpr hw.le)]
  exact le_antisymm (le_of_not_gt (fun he => (aux hy hw hg he).ne hv))
    (le_of_not_gt (fun he => (aux hx hv hd he).ne hw))

end OneSide
end Chambers.Ascend
