import AscendDunePondOpen261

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

theorem no_upper (h:Up p) (hg:Good p) (hw:Top p) (hs:¬circuit (model p))
    (ht:Touch 2 false f (codeP p)):NoUpper p:=by
  intro x hx
  obtain ⟨R,hR⟩:=dock ⟨hg,hs,h.zero,h.pos⟩ hw (enclosed_good hx.surrounds hx.zero)
    h.weak.ge ht ⟨x,.inr hx⟩
  have hr:=hR.free _ hx
  have hh:=hR.stem.part hx.ray.pos
  obtain ⟨t,he,h₀,hd⟩:=find_cross true (f:=Δ p (vertex p)) hr
    (fun t hu=>((hh t hu).regular h.zero).1.sub analyticAt_id) ⟨(sub_eq_zero.mpr hx.fix).le,hR.posD.le⟩
  exact (terminal_falls h.toRest h.angle h.score.ge t ⟨h.zero,h.pos,hh t he,sub_eq_zero.mp h₀⟩).not_ge hd
theorem clean (h:Up c) (hc:¬circuit (model c)) (hh:Touch 2 false f (codeP c)):
    Chambers.Hopf.Clean (model c) (vertex c):=by
  have hg:=good_center h
  have hl:=Channel.weak_back hg h.angle.le h.pole
  have hT:Top c:=by simpa using Channel.shelter (by simpa using hg) (by simpa using hl) hh
  have hn:=no_upper h hg hT hc hh
  have hr:=h.toRest
  have he:=hg.simple h.pole hc (fun _ hx=>(hn _ hx).elim) hl
  refine ⟨he.zero,he.positive,he.trace,he.simple,he.infinite,he.nocircuit,?_,he.only⟩
  intro z T hY
  have hg:=hY.projects
  rw [model_field] at hg
  obtain ⟨m,hm,hs⟩:=Basin.encloses hg
  have hy:=hT hg
  have hp:0<m.2:=by
    obtain ⟨r,_,_,hv⟩:=launches hg hs
    have :=hy (hv true)
    simpa [upperHalfPlane,launch] using this
  rw [h.toSun.upper_eq (good_center h).pure (m:=vertex c) hr.pos hr.zero hp hm] at hs
  obtain ⟨u,_,hu,he⟩:=launches hg hs
  exact hn _ ⟨hr.zero,hr.pos,disk_return hg hs hr.zero (horiz c) hu (he true) _ ⟨hu,le_rfl⟩,
    periodic_fixed hg hs hr.zero (horiz c) hu (he true)⟩
end Pond
end Splash

end Boom
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
