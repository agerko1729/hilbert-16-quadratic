import AscendDuneGladeArrive261
import AscendDuneDirectionBounds261
import AscendDunePlateauEnd261
import AscendDunePondEnd261
import AscendDuneRillEnd261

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
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D


namespace Glade
open FourCycles Confinement Restoration One.Stable
open Duets (Cold)
open Gulf (Rail Desk)
variable {p:Params} {a b t s:ℝ}
local notation "idx" => FourCycles.One.index

theorem sufficient (h:∀f g:Coeff,Height f → Height g → Visit f g):Last.tally 2 2 0≤2:=by
  apply double_reduction
  intro i j
  cases i <;> cases j
  · exact Stream.Rill.ordered
  · exact Arch.Arc.Loom.Boom.ordered
  · exact Plateau.ordered
  rintro p c hp hc ha hb
  exact h _ _ (arrived hp ha) (arrived hc hb)

end Glade

end Chambers.Ascend.Dune
