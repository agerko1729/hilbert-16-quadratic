import AscendDuneSillForbid261
import AscendDuneBraidWarm261
import AscendDuneRillEnd261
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

namespace Stream.Rill
open FourCycles Confinement Restoration One.Stable
open Arch.Arc.Loom
variable {p:Params} {s t:ℝ} {v:Shelf.Site}

namespace Sill
open Basin (Area)
variable {i:Plane} {B:ℝ} {u d:Base}

def Reach (f:Coeff):=∃p,Braid.Warm p∧Touch 2 true f (codeP p)
theorem Root.reaches (h:Root f c i B u):Reach f:=by
  obtain ⟨m,x,hz,hb,ht,h₀⟩:=h.hit
  let p:=body c u
  have he:p.α=0:=by
    by_contra he
    have hp:0<p.α:=h.area.alpha.lt_of_ne (Ne.symm he)
    rcases h₀ with hh|hx
    · exact he (zero_heat h.sunny hz.upper hz.zero hh.2)
    exact forbid h rfl (hb.facet h.good h.area hx hp) ht
  exact ⟨p,hb.shrink h.good h.area he,hb.touch⟩
theorem reaches (h:Rig 2 true c) (ht:0<c.θ):Reach (model c):=by
  obtain ⟨m,z,k⟩:=h
  obtain ⟨p,m,x,h⟩:=Braid.initial k ht (Access.from_join (.refl k.live))
  obtain ⟨i,B,u,h⟩:=root h
  exact h.reaches
theorem sufficient (h:∀f,Reach f→Arch.Twig.Tie.Home true f):Ordered 2 true false:=
  fun _ _ k j ht hh=>(h _ (reaches k ht)).same (h _ (reaches j hh))

end Sill
end Stream.Rill
end Chambers.Ascend.Dune
