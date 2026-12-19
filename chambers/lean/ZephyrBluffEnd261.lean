import ZephyrBluffDeep261
import ZephyrBluffEdge261
import ZephyrGlenHome261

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
variable {p d:Params} {s w:ℝ}

namespace Bluff
open Stream.Rill Brook
open Arch.Arc.Loom (Scene)
variable {t R:ℝ} {a:Scene p (vertex p)}
theorem bright (h:Air p) (hc:¬circuit (model p)) (hv:0<Ascend.score p) (ht:Touch 1 true f (codeP p)):Home f:=by
  rcases lt_trichotomy p.q (1/3) with hq|hq|hq
  · rcases lt_or_ge (Focused.strength p) 5 with hs|hs
    · exact Lake.home h (.inr hs) hv.le ht
    exact Bluff.deep ⟨⟨h.toSun,hs,hq,h.angle⟩,h.level,h.away,hv⟩ h.toGood ht hc
  · exact edge h hq hv ht
  exact Lake.home h (.inl hq) hv.le ht
theorem regular (h:Air p) (hc:¬circuit (model p)) (hv:Ascend.score p≠0) (ht:Touch 1 true f (codeP p)):Home f:=
  hv.lt_or_gt.elim (fun hh=>Glen.home ⟨h,hc,ht,hh⟩) (fun hh=>bright h hc hh ht)
end Bluff

end Zephyr
end Chambers.Ascend.Dune
