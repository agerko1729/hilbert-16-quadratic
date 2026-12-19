import AscendDuneWire261
import AscendDunePad261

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

namespace Sail
open Equal (Level Sound)
open Shelf (room grade)
open Bautin.Sky.Press (V)
variable {a r s t:ℝ}
structure Anchor (f:Coeff) (v:Shelf.Site) : Prop where
  visits : Arrives 1 true true f v
  tie : (param v).θ=0
  moor : Moor v
namespace Anchor
variable (h:Anchor f v)
include h
theorem flat:v.2.2.2=0:=h.moor.choose_spec.2
theorem good:Good (param v):=h.moor.choose_spec.1.toGood
theorem level:Level (param v):=⟨h.good.toSun,(h.good.sheet h.flat).pole,h.tie,h.good.away⟩
theorem near : ∀ᶠw in 𝓝 v,w.2.2.2=0 → (param w).θ=0 → Anchor f w := by
  have hk:¬circuit (model (param v)):=h.moor.choose_spec.1.safe
  have hu:=Limit.simple_no_circuit (fun _ he=>(h.good.pure _ he).ne') h.good.toSun.infinity hk
  filter_upwards [h.good.near,(Shelf.works h.good.left).eventually hu,
    h.visits.close h.moor] with w hw hu hh hz ht
  have hm:=hh hz ht
  exact ⟨hm,ht,hm.touch.berth hw hz hu ht.le⟩
theorem left (hu:Balance.u (param v)<0) (ha:Balance.m₀ (param v)≤(param v).A) :
    Balance.Home true f := by
  obtain ⟨t,ht,hw⟩:=((Sheet.sign_freq false).and_eventually (Sheet.changeA_reg.eventually h.near)).exists
  have hg:=hw h.flat h.tie
  apply Balance.home hg.visits.touch hg.good hg.flat hg.tie hu
  change ((param v).A+t-Balance.m₀ (param v))*(-1)<0
  change 0<t at ht
  linarith only [ha,ht]
end Anchor
theorem start_anchor (h:Rig 1 true c) (ht:c.θ<0) : ∃v,Anchor (model c) v := by
  obtain ⟨m,z,h⟩:=h
  obtain ⟨v,ha,he,hc,hs⟩:=Gulf.weak h ht
  obtain ⟨w,hw,hh,hm⟩:=Surge.reach ha.toGood he hc ha.well.region.theta (f:=model c) (by rwa [Shelf.record])
  exact ⟨_,hw,hh,hm⟩
end Sail
end Chambers.Ascend.Dune
