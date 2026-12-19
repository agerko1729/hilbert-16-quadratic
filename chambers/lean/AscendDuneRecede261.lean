import AscendDuneCool261
import AscendDuneStream261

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

variable {d:Params}
structure Lower (c d : Params) : Prop where
  q : c.q=d.q
  A : c.A=d.A
  gain : ∀{y:ℝ},0<y → d.C*y^2+d.e*y+d.j≤c.C*y^2+c.e*y+c.j

theorem Lower.heat (h:Lower c d) (ht:0<x) : Heat d (cool c x) := by
  refine ⟨h.q.symm,h.A.symm,fun {y} hy => ?_⟩
  dsimp [cool]
  linarith only [h.gain hy,ht]
theorem Rig.more (h:Rig n b c) : ∃a,0<a ∧ Rig n b (cool c a) := by
  have hw:Stays n b (model c) (param (codeP c)) := by
    rw [Shelf.recover];exact ⟨h,Access.from_join (.refl h.live)⟩
  obtain ⟨a,ha,hs⟩ := ((Sheet.sign_freq false).and_eventually ((cool_reg c).eventually hw.near)).exists
  exact ⟨a,ha,by simpa only [Shelf.recover] using hs.1⟩
theorem Lower.safe (h:Lower c d) (hg:Good d)
    (hf:∃a m z,0<a ∧ Glass n (cool c a) m z ∧ Descends (cool c a) m)
    (hm:Bautin.Sky.Mismatch d.flipped) : ¬circuit (model d) := by
  obtain ⟨a,m,z,ha,hf,hh⟩:=hf
  intro hc
  rcases hg.toSun.emits hg.pure hc with hu|hu
  · exact hf.cool hh (h.heat ha) hu
  obtain ⟨u⟩:=hu
  exact Wing.impossible u hg.toSun.flip.range hm
theorem Lower.clear (h:Lower c d) (hf:Rig 1 false c) (hg:Good d)
    (hm:Bautin.Sky.Mismatch d.flipped) : ¬circuit (model d) := by
  obtain ⟨a,ha,m,z,hw⟩ := hf.more
  exact h.safe hg ⟨a,m,z,ha,hw.toGlass,hw.falls⟩ hm

end Chambers.Ascend.Dune
