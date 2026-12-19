import AscendDuneRillDown261
import AscendDuneRillSquare261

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

def Arrived (f:Coeff):=∃p,Seed p∧Good p∧Touch 2 false f (codeP p)
theorem Arrived.same {g:Coeff} (h:Arrived f) (k:Arrived g):Visit f g:=by
  obtain ⟨p,u,hg,h⟩:=h
  obtain ⟨q,v,hh,k⟩:=k
  have T (w:Shelf.Site) (hw:w∈Bank.road '' Bank.base):Arch.Twig.Field (param w) false:=by
    obtain ⟨a,ha,rfl⟩:=hw
    exact trunk (Bank.valid ha).1 (Bank.valid ha).2
  have H (p:Params) (u:Seed p):outlet p∈Bank.road '' Bank.base:=⟨_,Bank.mem u.toSun u.angle,Bank.road_key u.toSun⟩
  have ht:=Arch.Twig.Field.path Bank.joined T (H p u) (H q v) (u.outlet hg h)
  have hk:=v.outlet hh k
  exact (T _ (H q v)).same (by simpa using ht) (by simpa using hk)

theorem sufficient (h:∀(f:Coeff) (p:Params) (m:Plane) (x:ℝ),Pin f p m x→ Arrived f):Ordered 2 false false:=by
  rintro p q ⟨m,z,u⟩ ⟨a,b,v⟩ hp hq
  obtain ⟨_,_,_,_,H⟩:=rise u hp (Access.from_join (.refl u.live))
  obtain ⟨_,_,_,_,T⟩:=rise v hq (Access.from_join (.refl v.live))
  exact (h _ _ _ _ H).same (h _ _ _ _ T)

end Stream.Rill
end Chambers.Ascend.Dune
