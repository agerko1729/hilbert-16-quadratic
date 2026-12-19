import ZephyrWaveQuiet261
import ZephyrWaveTrigger261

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
variable {c : Params} {z : Plane} 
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
variable {p:Params} {s w:ℝ}

namespace Tidepool
open Stream (P)
open Stream.Rill
open Arch.Arc.Loom (Scene)
open Slope (Peak)
open Slope.Ridge (pay)
variable {u d:Base} {t e T:ℝ} {i:Plane}
def drop:Base:=(0,0,-1)
def dives (a:Scene p m) (x:ℝ) (d:Base):=fderiv ℝ a.gap (pt p x) (crosswind p d,0)<0
def pathD (d:Base) (r:ℝ):=(1-r) • drop+r • d
theorem lower_field (w:Sun (Stream.Rill.body c u)) (t:ℝ):Stream.Rill.body c (u+t • drop)=cool (Stream.Rill.body c u) (-t):=by
  rw [←vertical w,Stream.Rill.bind,b_val w,h_val w]
  congr 1;unfold drop;ext <;> simp <;> rfl
theorem frame_add (p:Params) (u d:Base) (t:ℝ):Stream.Rill.frame p (u+t • d)=Stream.Rill.frame p u+t • crosswind p d:=by
  unfold Stream.Rill.frame crosswind;ext <;> dsimp <;> ring
end Tidepool

end Zephyr
end Chambers.Ascend.Dune
