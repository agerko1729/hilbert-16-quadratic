import AscendDuneSlide261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}


namespace Site
variable (u : Site)
def raw : Raw :=
  ⟨1/u.M, 1+u.N-2/u.M, 1/u.M-u.N, u.l-2*u.e/u.M,
    2*u.e/u.M-u.N*u.e-u.l, u.a+u.M*u.b-u.l*u.e+u.e^2/u.M,u.a⟩
def frame : Matrix2 := ((1,1),(u.M,0))
def point (z : Plane) := act u.frame z + (u.e,0)
theorem image (z : Plane) : u.point z=(z.1+u.M*z.2+u.e,z.1) := by simp [point,frame,act]
theorem det_frame : Affine.determinant u.frame= -u.M := by simp [frame,Affine.determinant,wedge]
def dual : Site := (u.1.swap,(-u.l,-u.e),u.2.2.swap)
def turn (z : Plane) : Plane := (-z.2,-z.1)
def switched : Matrix2 := ((0,-1),(-1,0))
theorem turn_eq (z : Plane) : act switched z+0=turn z := by simp [switched,turn,act]
theorem dualize : Pushes switched 0 (-u.emit) u.dual.emit := by
  apply Binest.push_vel (by norm_num [switched,Affine.determinant,wedge])
  intro z
  rw [Node.neg_vel,eval,eval,turn_eq]
  ext <;> dsimp [switched,act,turn,dual,M,N,e,l,a,b] <;> ring
end Site
variable {u : Site}
theorem Canvas.dual (h : Canvas u) : Canvas u.dual := ⟨h.ver,h.hor⟩
theorem pure_dual (h : Pure u.emit) : Pure u.dual.emit := by
  have he : Pure (-u.emit) := by simpa only [neg_one_smul] using h.scale (by norm_num : (-1:ℝ)≠0)
  exact Pure.pull u.dualize.inverse he

namespace Canvas
variable (h : Canvas u)
include h
theorem pos : 0<u.M := zero_lt_one.trans h.hor
theorem left : 0<u.raw.q := one_div_pos.mpr h.pos
theorem right : u.raw.q<1 := (div_lt_one h.pos).mpr h.hor
theorem tilt : 0<u.raw.B := by
  have he : 2/u.M<2 := (div_lt_iff₀ h.pos).mpr (by linarith only [h.hor])
  change 0<1+u.N-2/u.M
  linarith only [he,h.ver]
theorem small : u.raw.C<0 := sub_neg.mpr (h.right.trans h.ver)
theorem gap : 0<u.raw.B^2+4*(1-u.raw.q)*u.raw.C := by
  have he : u.raw.B^2+4*(1-u.raw.q)*u.raw.C=(u.N-1)^2 := by dsimp [Site.raw];ring
  rw [he];exact sq_pos_of_pos (sub_pos.mpr h.ver)
theorem push : Pushes u.frame (u.e,0) u.emit u.raw.make := by
  apply Binest.push_vel (by rw [Site.det_frame];exact neg_ne_zero.mpr h.pos.ne')
  intro z
  change vel u.raw.make (u.point z)=_
  rw [Site.image,Site.eval]
  have hv := h.pos.ne'
  ext <;> simp [act,Site.frame,vel,hom,Raw.make,Site.raw] <;> field_simp <;> ring
theorem pure (hh : Pure u.emit) : Pure u.raw.make := Pure.pull h.push.inverse hh
theorem mark (hz : vel u.emit m=0) : vel u.raw.make (u.point m)=0 := by
  rw [Site.point,h.push.forward,hz,act_zero]
end Canvas

end Chambers.Ascend.Dune
