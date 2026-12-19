import AscendDunePondWalk261
import AscendDuneTwigTie261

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
namespace Arch
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

open FourCycles (Params)
open Channel (Drag Hitch)
open Bautin.Sky (Mismatch)
variable {v:Shelf.Site}

open FourCycles.One (largeRadius index)
variable {a b:ℝ}

open Dune.Course (Lift Track pace power coeff transport)
variable {g:ℝ→Params} {speed:ℝ→ℝ} {d:ℝ→Base}

open Shelf (room)
local notation "idx"=>FourCycles.One.index
variable {k T : ℝ}

namespace Arc
open FourCycles Confinement Restoration One.Stable
open Load (Thread)
variable {b:Positive.Profile} {E:ℝ}

open FourCycles.Variation (κ)
open Motion (col Q)
open Joint (loc)

namespace Loom
open Knit (Key put key)
variable {u w:Shelf.Site} {D:Shelf.Site→ℝ}

namespace Boom
open Ends (Border)
local notation "bp"=>Ascend.base
variable {L R i:ℝ}

namespace Splash
open Course (signal precedes)
open Bautin.Sky.Flight (wing)
variable {u:Flight p} {d:Base} {v:Base}

namespace Pond
open Twig (Design Pole)
open Knit (stem Vars Graph frame)
open Squeeze (Sight)
local notation "DN"=>Knit.D
variable {u:Row}

theorem Clear.home (h:Clear f p):Twig.Tie.Home false f:=by
  let x:=-(idx p)
  have hx:-x=idx p:=neg_neg _
  have hp:-x∈I p:=by rw [hx];exact ⟨le_rfl,h.toUp.tall.le⟩
  let q:=routeP p x
  have he:q=route p (idx p):=by unfold q routeP;rw [hx]
  have hv:Twig.Tie.Eligible false q:=by
    rw [he]
    refine ⟨h.toUp.good ⟨le_rfl,h.toUp.tall.le⟩,h.toUp.level.weak,h.toUp.level.tie,rfl,?_⟩
    change 0<3*p.q-1;linarith only [h.toUp.high]
  have ht:∀ᶠs in 𝓝[<] x,Touch 2 false f (codeP (routeP p s)):=by
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_neg h.toUp.tall)] with s hs
    exact (h.move (Ioo_subset_Ico_self hs)).touch
  exact ⟨q,hv,(touch_closed _ _ _).mem_of_tendsto ((steady h.toUp hp).tendsto.mono_left nhdsWithin_le_nhds) ht⟩
theorem home (h:Destination f p):Twig.Tie.Home false f:=by
  obtain ⟨q,hq,hh,hc⟩:=shoot h
  exact Clear.home ⟨hq,hh.2.touch,hc⟩
end Pond
end Splash
theorem ordered:Ordered 2 false true:=ordered_of_weak (fun _ _ _ _ h k=>(Splash.Pond.home h).same (Splash.Pond.home k))

end Boom
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
