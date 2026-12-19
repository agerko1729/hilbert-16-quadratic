import HingeWall261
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

theorem line (hz:vel p.make z=0):z.1*z.2= -p.g:=by
  have h:=congrArg Prod.snd hz
  simp [vel,hom,Raw.make] at h
  linarith
theorem left (hz:vel p.make z=0) (hy:0<z.2) (hg:0<p.g):z.1<0:=
  neg_of_mul_neg_left ((line hz).trans_lt (neg_neg_of_pos hg)) hy.le
theorem xOrder (hm:vel p.make m=0) (hz:vel p.make z=0) (hy:0<m.2)
    (hg:0<p.g) (hh:m.2<z.2):m.1<z.1:=by
  apply lt_of_mul_lt_mul_right _ (hy.trans hh).le
  rw [line hz,←line hm]
  exact mul_lt_mul_of_neg_left hh (left hm hy hg)
def cut (p:Raw) (x y:ℝ):=(1-p.q)*x^2-p.B*x*y-p.C*y^2
theorem chord (hm:vel p.make m=0) (hz:vel p.make z=0):
    Affine.wedge (z-m) (act (jac p.make m) (z-m))=
    -(z.2-m.2)*cut p (z.1-m.1) (z.2-m.2):=by
  have a:=congrArg Prod.fst hm
  have b:=congrArg Prod.fst hz
  have c:=line hz
  have d:=line hm
  simp [vel,hom,Raw.make] at a b
  simp [Affine.wedge,act,jac,Raw.make,cut]
  linear_combination (z.1-m.1)*(c-d)-(z.2-m.2)*(b-a)
theorem factor (hr:E p r):cut p x y=(x-r*y)*((1-p.q)*x+((1-p.q)*r-p.B)*y):=by
  unfold cut E at *
  linear_combination y^2*hr
theorem inner (hr:Ray p r) (hc:0<p.C):0<(1-p.q)*r-p.B:=by
  apply pos_of_mul_pos_left _ hr.1.le
  nlinarith only [hr.2.1,hc]
theorem lineDown (hd:Double p m) (hz:vel p.make z=0) (hh:m.2<z.2)
    (hr:Ray p r) (hf:Family p M N):side p r z<side p r m:=by
  have hx:=xOrder hd.1.zero hz hd.1.pos hf.leading.2.2 hh
  have ht:0<(jac p.make m).1.2:=by simpa [jac,Raw.make] using hd.1.pos
  have hn:z-m≠0:=sub_ne_zero.mpr fun h=>hh.ne' (congrArg Prod.snd h)
  have h:=pos_of_mul_pos_right ((Wheel.Wash.focus hd.view.2.2).sign hn) ht.le
  rw [chord hd.1.zero hz,factor hr.2.1] at h
  have hs:=neg_of_mul_pos_right h (neg_nonpos.mpr (sub_nonneg.mpr hh.le))
  have ha:=inner hr hf.leading.2.1
  have hb:0<1-p.q:=by linarith only [hf.leading.1]
  have hq:=neg_of_mul_neg_left hs
    (add_pos (mul_pos hb (sub_pos.mpr hx)) (mul_pos ha (sub_pos.mpr hh))).le
  unfold side
  exact sub_lt_sub_right (mul_lt_mul_of_pos_left (by linarith only [hq]) hr.2.2) _

end South
end Slope
end Chambers.Rock.Spring
