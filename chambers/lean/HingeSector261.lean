import HingeBack261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Spring
open Offset (Raw)
open FourCycles Confinement One.Stable Ascend
open Ascend.Basin.Peak (tail tail_le)
open Ascend.Basin.Vale (passes passage pace)
open Surge.Fold (Book point)
open Surge.Fold.Book (W V)
open Ascend.Basin.Shove (Key)
variable {f:Coeff} {p:Raw} {m:Plane} {G:Set Plane} {x y s t M N:ℝ} {v:Key}
open Chambers.Affine
namespace Slope
variable {r:ℝ} {z:Plane}
namespace South
variable {u w:Plane} {k:ℝ}

def sec (z w:Plane):=(w.1-z.1)/(w.2-z.2)
def wing (p:Raw) (z:Plane) (t:ℝ):=Affine.wedge (t,1) (act (jac p.make z) (t,1))
def cubic (p:Raw) (z:Plane) (t:ℝ):=t*wing p z t-(z.2*t+z.1)*cut p t 1

theorem flap (hw:w.2≠z.2):Affine.wedge (w-z) (act (jac p.make z) (w-z))=
    wing p z (sec z w)*(w.2-z.2)^2:=by
  unfold wing sec
  simp [Affine.wedge,act]
  field_simp
  <;>ring
theorem uniqueY (hg:0<p.g) (hz:vel p.make z=0) (hw:vel p.make w=0) (hy:w.2=z.2):w=z:=by
  have ht:z.2≠0:=right_ne_zero_of_mul ((line hz).trans_ne (neg_ne_zero.mpr hg.ne'))
  exact Prod.ext (mul_right_cancel₀ ht (by rw [line hz,←hy,line hw])) hy
theorem lever (hz:vel p.make z=0) (hw:vel p.make w=0) (hy:w.2≠z.2):w.2*sec z w= -z.1:=by
  unfold sec;field_simp
  linear_combination (line hw)-(line hz)
theorem root (hz:vel p.make z=0) (hw:vel p.make w=0) (hy:w.2≠z.2):cubic p z (sec z w)=0:=by
  have h:=chord hz hw
  rw [flap hy] at h
  have hc:cut p (w.1-z.1) (w.2-z.2)=cut p (sec z w) 1*(w.2-z.2)^2:=by
    unfold cut sec;field_simp
    <;>ring
  rw [hc,←mul_assoc] at h
  have ha:=mul_right_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr hy)) h
  unfold cubic
  rw [ha]
  linear_combination -cut p (sec z w) 1*(lever hz hw hy)
theorem barrier (ht:E p t):cubic p z t=t*wing p z t:=by
  have hh:cut p t 1=0:=by unfold cut E at *;linear_combination ht
  simp [cubic,hh]
theorem keep (hx:wing p z x≤0) (hy:wing p z y≤0) (ht:0<wing p z t) (hz:0<z.2):
    0<(t-x)*(t-y):=by
  wlog H:x≤y generalizing x y
  · rw [mul_comm];exact this hy hx (le_of_not_ge H)
  rcases lt_or_ge t x with hh|hh
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr hh) (sub_neg.mpr (hh.trans_le H))
  rcases lt_or_ge y t with hk|hk
  · exact mul_pos (sub_pos.mpr (H.trans_lt hk)) (sub_pos.mpr hk)
  have hl:x<y:=lt_of_le_of_ne H (by rintro rfl;exact ht.not_ge ((le_antisymm hh hk) ▸ hx))
  have he:(y-x)*wing p z t=(y-t)*wing p z x+(t-x)*wing p z y-(y-x)*z.2*(t-x)*(y-t):=by
    simp [wing,Affine.wedge,act,jac,Raw.make];ring
  have hp:0≤(y-x)*z.2*(t-x)*(y-t):=by positivity
  linarith only [he,hp,mul_pos (sub_pos.mpr hl) ht,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hh) hy,
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hk) hx]

end South
end Slope
end Chambers.Rock.Spring
