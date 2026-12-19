import HingeSector261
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
def bar (p:Raw) (z:Plane) (x y t:ℝ):=p.q*z.2*(t+x+y)-p.q*z.1-p.d
theorem divide (h:x≠y) (hx:cubic p z x=0) (hy:cubic p z y=0):
    cubic p z t=(t-x)*(t-y)*bar p z x y t:=by
  simp [cubic,wing,Affine.wedge,act,jac,Raw.make,cut,bar] at hx hy ⊢
  apply mul_left_cancel₀ (sub_ne_zero.mpr h)
  linear_combination (t-y)*hx+(x-t)*hy
theorem only_one (hf:Family p M N) (hd:Double p m) (hr:Ray p r) (hz:Hot p r z)
    (ha:0<side p r z) (hx:cubic p z x=0) (hy:cubic p z y=0)
    (hs:wing p z x≤0) (ht:wing p z y≤0):x=y:=by
  by_contra hn
  have hp:0<wing p z r:=ha.trans_eq (jac_eq hr.2.1).symm
  let k:=other p r
  have hk:=other_eq hf.leading.1 hr
  have hv:0<wing p z k:=(signs hf hd hr hz ha).trans_eq (jac_eq hk).symm
  have hq:=negative hf.leading.1 hf.leading.2.1 hr
  have hw:bar p z x y k<0:=neg_of_mul_neg_right
    ((divide hn hx hy).symm.trans_lt ((barrier hk).trans_lt (mul_neg_of_neg_of_pos hq hv)))
    (keep hs ht hv hz.y).le
  have hu:0<bar p z x y r:=pos_of_mul_pos_right
    (lt_of_lt_of_eq (mul_pos hr.1 hp) ((barrier hr.2.1).symm.trans (divide hn hx hy)))
    (keep hs ht hp hz.y).le
  unfold bar at hw hu
  linarith only [hw,hu,mul_lt_mul_of_neg_left (hq.trans hr.1) (mul_neg_of_neg_of_pos hf.leading.1 hz.y)]
theorem edge (hf:Family p M N) (hd:Double p m) (hr:Ray p r) (hz:Hot p r z)
    (ha:0<side p r z) (hw:vel p.make w=0) (hn:w≠z) (hm:w≠m):
    0<Affine.wedge (w-z) (act (jac p.make z) (w-z)):=by
  have hj:0<det p.make m:=(good_det hd.view.2.2).trans_eq (field_det ..)
  have hzm:m≠z:=by rintro rfl;exact hz.det.not_ge hj.le
  have hyw:w.2≠z.2:=mt (uniqueY hf.leading.2.2 hz.zero hw) hn
  have hym:m.2≠z.2:=mt (uniqueY hf.leading.2.2 hz.zero hd.1.zero) hzm
  have hk:0<(jac p.make m).1.2:=by simpa [jac,Raw.make] using hd.1.pos
  have ht:=pos_of_mul_pos_right ((Wheel.Wash.focus hd.view.2.2).sign (sub_ne_zero.mpr hzm.symm)) hk.le
  rw [chord hd.1.zero hz.zero] at ht
  have hu:wing p z (sec z m)<0:=by
    apply neg_of_mul_neg_left _ (sq_nonneg (m.2-z.2))
    rw [←flap hym,chord hz.zero hd.1.zero]
    unfold cut at *
    linarith only [ht]
  rw [flap hyw]
  apply mul_pos _ (sq_pos_of_ne_zero (sub_ne_zero.mpr hyw))
  by_contra! hh
  have he:=only_one hf hd hr hz ha (root hz.zero hw hyw) (root hz.zero hd.1.zero hym) hh hu.le
  have hu:=lever hz.zero hw hyw
  rw [he] at hu
  have ha:=right_ne_zero_of_mul (hu.trans_ne (neg_ne_zero.mpr (left hz.zero hz.y hf.leading.2.2).ne))
  exact hm (uniqueY hf.leading.2.2 hd.1.zero hw (mul_right_cancel₀ ha (hu.trans (lever hz.zero hd.1.zero hym).symm)))

end South
end Slope
end Chambers.Rock.Spring
