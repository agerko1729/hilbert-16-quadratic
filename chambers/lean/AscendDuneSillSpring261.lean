import AscendDuneSillEnd261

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

def Spring (f:Coeff):=∃p,Braid.Warm p∧Braid.bud f p 0
theorem Root.springs (h:Root f c i B u):Spring f:=by
  obtain ⟨m,x,hz,hb,ht,h₀⟩:=h.hit
  let p:=body c u
  have he:p.α=0:=by
    by_contra he
    have hp:0<p.α:=h.area.alpha.lt_of_ne (Ne.symm he)
    rcases h₀ with hh|hx
    · exact he (zero_heat h.sunny hz.upper hz.zero hh.2)
    exact forbid h rfl (hb.facet h.good h.area hx hp) ht
  have hw:=hb.shrink h.good h.area he
  rcases h₀ with ⟨rfl,_⟩|hx
  · exact ⟨p,hw,hb⟩
  have hh:m=vertex p:=(h.good.toSun.upper_eq h.good.pure hw.pos hw.mark.zero hz.upper hz.zero)
  subst m;exact (hw.empty x hx).elim
theorem springs (h:Rig 2 true c) (ht:0<c.θ):Spring (model c):=by
  obtain ⟨m,z,k⟩:=h
  obtain ⟨p,m,x,h⟩:=Braid.initial k ht (Access.from_join (.refl k.live))
  obtain ⟨i,B,u,h⟩:=root h
  exact h.springs
theorem spring_sufficient (h:∀f,Spring f→Arch.Twig.Tie.Home true f):Ordered 2 true false:=
  fun _ _ k j ht hh=>(h _ (springs k ht)).same (h _ (springs j hh))

end Sill
end Stream.Rill
end Chambers.Ascend.Dune
