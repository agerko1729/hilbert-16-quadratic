import HingeChord261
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
theorem under (hq:p.q<0) (hr:Ray p r) (hc:0<p.C) (hx:m.1<z.1) (hy:m.2<z.2):
    bend p r z<bend p r m:=by
  have h:bend p r z-bend p r m=beta p r*(p.q*(z.1-m.1)-((1-p.q)*r-p.B)*(z.2-m.2)):=by
    unfold bend side cross beta
    ring
  apply sub_neg.mp
  rw [h]
  exact mul_neg_of_pos_of_neg hr.2.2 (sub_neg.mpr ((mul_neg_of_neg_of_pos hq (sub_pos.mpr hx)).trans
    (mul_pos (inner hr hc) (sub_pos.mpr hy))))
theorem minus {a b c d:ℝ} (ha:0<a) (hc:a<c) (hb:b<d) (h:a*b=c*d):d<0:=by
  by_contra! hn
  exact (lt_of_lt_of_le (mul_lt_mul_of_pos_left hb ha) (mul_le_mul_of_nonneg_right hc.le hn)).ne h
theorem signs (hf:Family p M N) (hd:Double p m) (hr:Ray p r) (hz:Hot p r z) (ha:0<side p r z):
    0<side p (other p r) z:=by
  obtain ⟨hq,hc,hg⟩:=hf.leading
  let k:=other p r
  have hn:k<0:=negative hq hc hr
  have he:E p k:=other_eq hq hr
  have hv:=first he hd
  by_cases hy:z.2≤m.2
  · have hx:z.1≤m.1:=by
      apply le_of_mul_le_mul_right _ hd.1.pos
      rw [line hd.1.zero,←line hz.zero]
      exact mul_le_mul_of_nonpos_left hy (left hz.zero hz.y hg).le
    apply lt_of_lt_of_le hv
    unfold side
    apply sub_le_sub_right
    exact mul_le_mul_of_nonpos_left (sub_le_sub hx (mul_le_mul_of_nonpos_left hy hn.le)) (back hq hc he hn).le
  have hy:=lt_of_not_ge hy
  have hx:=xOrder hd.1.zero hz.zero hd.1.pos hg hy
  have eq (r:ℝ) (h:E p r):side p r z*bend p r z=side p r m*bend p r m:=by
    linarith only [South.split h hd.1.zero,South.split h hz.zero]
  have hs:=under hq hr hc hx hy
  have hh:=minus ha (lineDown hd hz.zero hy hr hf) hs (eq r hr.2.1)
  have hz' := (lower hr.2.1 he (hn.trans hr.1) hz.heat (left hz.zero hz.y hg) hq).trans (hs.trans hh)
  have hm' := (lower hr.2.1 he (hn.trans hr.1) hd.2 (left hd.1.zero hd.1.pos hg) hq).trans hh
  exact pos_of_mul_neg_left ((eq k he).trans_lt (mul_neg_of_pos_of_neg hv hm')) hz'.le

end South
end Slope
end Chambers.Rock.Spring
