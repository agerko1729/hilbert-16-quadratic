import AscendDuneGullyEnd261
import AscendDuneShared261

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
open Duets (Limits Free Stem)
variable {R : ℝ}

def Crossing (n:ℕ) (b:Bool):=∀{c:Params},Rig n b c → 0<c.θ →∃d, Stays n b (model c) d ∧ d.θ<0
theorem Crossing.joins (h:Crossing n b) (hs:Ordered n b true):linked n b:=by
  have hr (c:Params) (hc:Rig n b c):∃d,Stays n b (model c) d ∧ d.θ<0:=by
    rcases lt_trichotomy c.θ 0 with ht|ht|ht
    · exact ⟨c,⟨hc,Access.from_join (.refl hc.live)⟩,ht⟩
    · exact hc.bias ht true
    exact h hc ht
  intro c d m z s t hc hd
  obtain ⟨v,hv,hv'⟩:=hr c ⟨_,_,hc⟩
  obtain ⟨w,hw,hw'⟩:=hr d ⟨_,_,hd⟩
  exact (hv.2.trans (hs hv.1 hw.1 hv' hw')).trans hw.2.symm
theorem single_reduction (h:Ordered 1 false true) (k:Crossing 1 true):Last.tally 1 2 0≤2:=
  signed_short (by decide) (k.joins Sail.ordered) (Crossing.joins Stream.bridge h)
theorem double_reduction (h:∀b e,Ordered 2 b e):Last.tally 2 2 0≤2:=
  signed_short (by decide) ((Sheet.paired true).merge (h true true) (h true false))
    ((Sheet.paired false).merge (h false true) (h false false))

end Chambers.Ascend.Dune
