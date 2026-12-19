import AscendDuneSeam261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c : Params} {z : Plane} {b : Bool}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
variable {v : Shelf.Site}
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
open Duets (regular_cross)
open FourCycles.Restoration FourCycles.One.Stable
local notation "Δ" => Duets.D
open Fence.Port (Pair)
variable {x y : ℝ}

namespace Breakwater
open Equal (Level)
open Bautin.Sky (res)
variable (h:Level c) (v:Flight c) {a r s t:ℝ}
def B (c:Params) := c.k*c.β/c.t^2
def j (c:Params) := (1+3*c.q)/(1+c.q)
def M (c:Params) (x:ℝ) := (c.q+x)*c.t/c.k
def H (v:Flight c) (y:ℝ) := (c.k/c.t)*v.tangent y-c.q
def R (c:Params) (x y:ℝ) := (c.q+x)*y^2/c.k+(c.A-1)*y+c.q*c.A/(1+c.q)
def E (c:Params) (x y:ℝ) := x*(1-x)*y^2+(2*(1-c.A)*x-B c)*y+c.A*(B c-j c*x)
include h
theorem tpos : 0<c.t:=by have :=h.left;unfold Params.t;positivity
theorem bpos : 0<B c:=div_pos (mul_pos h.toSun.k_pos h.away) (sq_pos_of_pos (tpos h))
theorem recover (y:ℝ) : M c (H v y)=v.tangent y := by
  have :=h.toSun.k_pos
  have :=tpos h
  unfold M H;field_simp;ring
theorem run (x y:ℝ) : Flight.run c (M c x) y = c.t*R c x y := by
  have :=h.left
  have :=h.toSun.k_pos
  unfold Flight.run Bautin.Sky.off Bautin.Sky.dip Bautin.Sky.g M R Params.t
  field_simp;ring
theorem press (x y:ℝ) : res c (M c x) y = c.t^2/c.k*E c x y := by
  have hq:=h.left
  have hk:=h.toSun.k_pos
  have hm:=h.toSun.range.2.2.2
  unfold res M E B j Bautin.Sky.off Bautin.Sky.dip Bautin.Sky.g
  rw [c.interpolate_j h.pos hm,c.interpolate_e h.pos hm,h.weak,h.C]
  unfold Params.t;field_simp
  unfold Params.k;ring
theorem power (x y:ℝ) : E c x y+c.k*x*R c x y=(y-c.A)*((1+c.q)*(1+y)*x-B c) := by
  have :=h.left
  have :=h.toSun.k_pos
  unfold E R j;field_simp
  unfold Params.k;ring
def D (v:Flight c) (y:ℝ) := y*R c (H v y) y
theorem pos (hy:0<y):0<D v y := by
  have hu:=v.run_pos hy
  rw [←recover h v y,run h] at hu
  exact mul_pos hy (pos_of_mul_pos_right hu (tpos h).le)
theorem speed (hy:0<y) : HasDerivAt (H v) (E c (H v y) y/D v y) y := by
  apply (((v.tangent_rate hy).const_mul (c.k/c.t)).sub_const c.q).congr_deriv
  have :=h.toSun.k_pos
  have :=tpos h
  have : 0<R c (H v y) y:=pos_of_mul_pos_right (pos h v hy) hy.le
  rw [Flight.ratioTerm,←recover h v y,run h,press h,D];field_simp
theorem finish : Tendsto (H v) atTop (𝓝 0) := by
  have hx: c.k/c.t*Bautin.Sky.slope v.b-c.q=0:=by
    have :=tpos h
    have he: c.k*Bautin.Sky.slope v.b=c.q*c.t:=by
      simpa [Flight.high,Flight.low,Params.t,div_eq_mul_inv] using (Wing.common v h.tie).1
    field_simp;linarith only [he]
  rw [←hx]
  exact (v.end_high.const_mul _).sub_const _
end Breakwater
end Chambers.Ascend.Dune
