import ZephyrShear261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {q0 : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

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

open Bautin.Sky (Tent res off dip g)
namespace Zephyr
variable {p d:Params} {s w:ℝ}

namespace Shear
variable (h:Shear p d s w)
include h
theorem run (u y:ℝ):Flight.run p (s/w*u) (w*y)=s*w*Flight.run d u y:=by
  unfold Flight.run
  rw [←h.pole,←h.dip_eq,←h.off_eq]
  field_simp [h.width.ne']
theorem response (u y:ℝ):res p (s/w*u) (w*y)+(s/w-1)*s*w*Flight.run d u y=s^2*res d u y:=by
  unfold res Flight.run
  have hz:=h.origin
  rw [←h.pole] at hz
  have hw:=h.width.ne'
  have he:(s/w-1)*(s*w*g d)=(s-w)*s*g d:=by field_simp
  rw [he] at hz
  rw [←h.pole,←h.dip_eq,←h.off_eq,←h.offset,h.k,h.q]
  field_simp
  linear_combination -y^2*h.bend-y*h.linear-hz

theorem lesser (a:ℝ) (ha:2*d.k*a<1) (he:d.k*a^2-a=d.C):2*p.k*(s/w*a)<1:=by
  rw [h.k] at ha he
  have hp:=mul_pos (sq_pos_of_pos h.width) h.sun.gap
  have hpos:=mul_pos h.pos (sub_pos.mpr ha)
  have hd:0<(s*(1-2*p.k*a))^2-(s-w)^2:=by
    have hi:(s*(1-2*p.k*a))^2-(s-w)^2=w^2*(1+4*p.k*p.C)+2*w*(s-w):=by
      linear_combination 4*p.k*s^2*he+4*p.k*h.bend
    rw [hi]
    exact add_pos_of_pos_of_nonneg hp (mul_nonneg (by linarith only [h.width]) (sub_nonneg.mpr h.speed))
  have hr:s-w<s*(1-2*p.k*a):=by
    exact (sq_lt_sq₀ (sub_nonneg.mpr h.speed) hpos.le).mp (sub_pos.mp hd)
  rw [show 2*p.k*(s/w*a)=2*p.k*a*s/w by ring]
  exact (div_lt_one h.width).mpr (by linarith only [hr])
end Shear

end Zephyr
end Chambers.Ascend.Dune
