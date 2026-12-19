import AscendDuneGullyVelocity261
import AscendDuneRidgeBreach261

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
open Duets (Limits Free Stem)
variable {R : ℝ}

namespace Stream.Lowland
variable {t s l:ℝ}
variable (h:Initial c s)

local notation "V" => Bautin.Sky.Press.V
namespace Initial
include h
theorem corrected (hx:x∈Ioo 0 s) (ht:C c s x∈Icc (c.C-c.θ) c.C):Nonempty (Correct (line c s) x):=by
  have hh:=Ioo_subset_Ioc_self hx
  let p:=line c s x
  have hr:0<W₁ p:=h.boundW hh
  have hu:=h.surplus x
  have hv:=h.rise hh ht
  have ha:=hx.1
  have hl:=sub_pos.mpr (h.above hx)
  have hd:0<eta c s x:=by unfold eta;positivity
  refine ⟨⟨ell c s x,CD c s x,-2*x*CD c s x,x^2*CD c s x+eta c s x*gap c s x*W₁ p,?_,h.curveD hh,?_,?_,hv,?_,?_⟩⟩
  · rw [←h.velocity hh];exact h.derivative hh
  · apply (h.derivative_e hh).congr_deriv;rw [h.ve hh];ring
  · apply (h.derivative_j hh).congr_deriv;rw [h.vj hx ht];unfold p;ring
  · linarith only [show 0<CD c s x*(eta c s x*gap c s x*W₁ p) by positivity]
  apply right_ne_zero_of_mul (a:=ell c s x)
  rw [←h.velocity hh]
  have hm:=h.room_pos (Ioc_subset_Icc_self hh)
  unfold AD;positivity
end Initial
end Stream.Lowland

end Chambers.Ascend.Dune
