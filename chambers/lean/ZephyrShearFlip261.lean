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

open Bautin.Sky (Tent res off g)
local notation "δ₀" => Bautin.Sky.dip
namespace Zephyr
variable {p d:Params} {s w:ℝ}

namespace Shear
variable (h:Shear p d s w)
include h
theorem mirror:Shear p.flipped d.flipped (1/w) (1/s):=by
  have ha:=h.day.pos.ne'
  have hw:=h.width.ne'
  have hs:=h.pos.ne'
  have hq:1+2*p.q≠0:=h.sun.range.2.2.2
  refine ⟨h.sun.flip,one_div_pos.mpr h.pos,one_div_le_one_div_of_le h.width h.speed,h.q,?_,?_,?_,?_,?_⟩
  · dsimp [Params.flipped];rw [←h.axis];field_simp
  · dsimp [Params.flipped];have hh:=h.offset
    rw [←h.axis] at hh ⊢
    field_simp
    linarith only [hh]
  · dsimp [Params.flipped];field_simp;linear_combination h.bend
  · dsimp [Params.flipped];rw [←h.axis];field_simp
    linear_combination - h.linear
  · have hv:=h.origin
    dsimp [g,Params.flipped] at hv ⊢
    rw [←h.axis] at hv ⊢
    field_simp at hv ⊢
    linear_combination hv
end Shear

end Zephyr
end Chambers.Ascend.Dune
