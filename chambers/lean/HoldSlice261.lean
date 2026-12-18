import WallFrame261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold.Wall.Params
open Chambers.Affine
variable (p:Params)
def mid (x y:Plane):Plane:=((x.1+y.1)/2,(x.2+y.2)/2)
def slice (x y a:Plane):=(p.cubeD x.1 x.2 a.1 a.2+
  4*p.cubeD (mid x y).1 (mid x y).2 a.1 a.2+p.cubeD y.1 y.2 a.1 a.2)/6
theorem Simpson (x y:Plane):p.cube x.1 x.2-p.cube y.1 y.2=p.slice x y (x-y):=by
  unfold slice mid cubeD cube leadD lead
  simp only [Prod.fst_sub,Prod.snd_sub];ring
theorem slice_linear (x y a b:Plane) (u v:ℝ):p.slice x y (u • a+v • b)=
    u*p.slice x y a+v*p.slice x y b:=by
  unfold slice cubeD leadD
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul];ring
def slope (a x:Plane):=p.slice (p.frame x) p.axis.1 a/(p.g*determinant p.axis)
def value (x:Plane):=p.cube (p.frame x).1 (p.frame x).2/(p.g*determinant p.axis)
theorem smooth_slope (a:Plane):ContDiff ℝ 1 (p.slope a):=by
  unfold slope slice mid frame act cubeD lead leadD;fun_prop
theorem smooth_value:ContDiff ℝ 1 p.value:=by unfold value frame act cube lead;fun_prop
variable {p}
theorem Seed.peg (h:Seed p):p.cube p.axis.1.1 p.axis.1.2=0:=by
  change p.cube p.l (-p.l*p.i)=0
  have hh:lead p.l (-p.l*p.i)=0:=by unfold lead l;field_simp [h.center.ne'];unfold i;ring
  rw [cube,hh];unfold const0 e l
  field_simp [h.center.ne'];unfold i;ring
theorem Seed.parts (h:Seed p) (x:Plane):p.value x=(x.1-1)*p.slope p.axis.1 x+x.2*p.slope p.axis.2 x:=by
  have he:p.frame x-p.axis.1=(x.1-1) • p.axis.1+x.2 • p.axis.2:=by
    ext <;>simp [frame,act] <;>ring
  have hh:=p.Simpson (p.frame x) p.axis.1
  rw [h.peg,sub_zero,he,slice_linear] at hh
  unfold value slope;rw [hh];ring
end Chambers.Sct.Hold.Wall.Params