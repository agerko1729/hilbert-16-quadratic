import ZephyrWeakCalm261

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

namespace Lane
open Stream.Rill (Seed)
open Stream
variable {u:Shelf.Site}
def marks:Set Shelf.Site:={v|Seed (param v)∧Good (param v)}
theorem nursing (h:v∈marks):v.2.2.2=0 ∧ (Touch 1 true f v→Nurture 1 true v):=by
  let a:Air (param v):=⟨h.2,h.1.angle,h.1.pole⟩
  exact a.continues (a.calm h.1.miss) (.inr (.inl h.1.size))
theorem coast (hg:Good p) (h:Seed p):Touch 1 true f (codeP p)↔Touch 1 true f (Rill.outlet p):=by
  let S:=Rill.site p '' Rill.span p
  have he:ContinuousOn (Rill.site p) (Rill.span p):=fun s hs=>(Rill.steady (h.inside hs)).continuousWithinAt
  have hS:IsPreconnected S:=isPreconnected_uIcc.image _ he
  have hu:codeP p∈S:=⟨_,left_mem_uIcc,h.starts hg⟩
  have hv:Rill.outlet p∈S:=⟨_,right_mem_uIcc,rfl⟩
  have hp:S⊆marks:=by
    rintro _ ⟨s,hs,rfl⟩
    have ha:=h.inside hs
    refine ⟨Rill.seed h.toSun h.angle ha,?_⟩
    rw [Rill.span,uIcc_eq_union] at hs
    exact hs.elim (fun h'=>h.ascending hg ha h'.1 h'.2) (h.descending hg)
  exact ⟨fun ht=>ht.spread hS hu (fun _ h'=>nursing (hp h')) _ hv,fun ht=>ht.spread hS hv (fun _ h'=>nursing (hp h')) _ hu⟩
theorem connect (hg:Good p) (h:Seed p) (hh:Touch 1 true f (codeP p)) (hq:Good d) (hk:Seed d):Touch 1 true f (codeP d):=by
  have ho (p:Params) (u:Seed p):Rill.outlet p∈Rill.Bank.road '' Rill.Bank.base:=⟨_,Rill.Bank.mem u.toSun u.angle,Rill.Bank.road_key u.toSun⟩
  apply (coast hq hk).mpr
  apply ((coast hg h).mp hh).spread Rill.Bank.joined (ho p h) _ _ (ho d hk)
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨hu,hv⟩:=Rill.Bank.valid ha
  exact nursing ⟨Rill.seed hu hv (Rill.between hu),(Rill.trunk hu hv).toGood⟩
end Lane

end Zephyr
end Chambers.Ascend.Dune
