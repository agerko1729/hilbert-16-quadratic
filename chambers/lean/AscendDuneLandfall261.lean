import AscendDuneSmooth261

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

namespace Stream
variable {d:Params} {t:ℝ}
structure Land (f:Coeff) (c:Params) : Prop extends Trim c where
  good:Good c
  safe:¬circuit (model c)
  arrives:Arrives 1 false false f (codeP c)
def Goal (f:Coeff):=∃d,Stays 1 false f d ∧ d.θ<0
theorem shore (h:Rig 1 false c) (ht:0<c.θ):Land (model c) c:=by
  have hu:Stays 1 false (model c) (param (codeP c)):=by
    rw [Shelf.recover];exact ⟨h,Access.from_join (.refl h.live)⟩
  obtain ⟨m,z,h⟩:=h
  exact ⟨trim h (by decide) ht,h.good,fun e=>(regular_iff _).mp h.live (.inr (.inr (.inr e))),
    (show Touch _ _ _ _ from hu.near.frequently).arrives (by simpa using h.toSun) (by simpa [side] using ht)⟩
theorem Land.sound (h:Land f c):Sound c:=⟨h.toCourse,h.good,h.safe⟩
theorem Land.cross (h:Land f c) (ht:c.θ=0) : Goal f:=by
  have hs:Sound (param (codeP c)):=by rw [Shelf.recover];exact h.sound
  exact h.arrives.crosses hs.good hs.safe hs.top (by rwa [Shelf.recover])
theorem Land.sustains (h:Land f c) : Sustains 1 false false (codeP c):=by
  have hs:Sound (param (codeP c)):=by rw [Shelf.recover];exact h.sound
  exact (h.arrives.touch.pontoon hs.good hs.safe hs.top).sustains
theorem Land.hot (h:Land f c) (ht:0<c.θ):∃a,0<a ∧ Rig 1 false (cool c a):=by
  rcases h.trace.eq_or_lt with he|he
  · exact h.sustains.signed (h.good.rest he) ht
  have hv:0<(codeP c).2.2.2:=by
    change 0<Ascend.height _ _
    rw [←height_eq h.toSun.range,start h.toSun]
    exact mul_pos (neg_pos.mpr he) (add_pos zero_lt_one h.pos)
  have hu:=h.sustains.self_of_nhds ⟨hv,show side false (param (codeP c)).θ by rwa [Shelf.recover]⟩
  rw [Shelf.recover] at hu
  exact hu.more
theorem Land.safe_at (h:Land f c) (ht:0<c.θ) (hl:Lower c d) (hk:Good d) (hd:Course d) :
    ¬circuit (model d):=by
  obtain ⟨a,ha,m,z,h'⟩:=h.hot ht
  exact hl.safe hk ⟨a,m,z,ha,h'.toGlass,h'.falls⟩ hd.back
theorem Land.advance {g:ℝ→Params} (h:Land f c) (ht:0<t)
    (h₀:g 0=c) (hr:∀s∈Icc 0 t,ContinuousAt (fun u=>codeP (g u)) s)
    (hs:∀s∈Icc 0 t,Trim (g s) ∧ Good (g s) ∧ ¬circuit (model (g s)))
    (hm:∀s∈Ico 0 t,0<(g s).θ):Land f (g t):=by
  obtain ⟨hh,hu,hv⟩:=hs _ ⟨ht.le,le_rfl⟩
  refine ⟨hh,hu,hv,sound_path (g:=fun r=>codeP (g r)) ht ?_ hr ?_⟩
  · simpa only [h₀] using h.arrives.touch
  intro s hs'
  obtain ⟨hh,hu,hv⟩:=hs s (Ico_subset_Icc_self hs')
  simp only [Shelf.recover]
  exact ⟨⟨hh.toCourse,hu,hv⟩,hm s hs'⟩
end Stream

end Chambers.Ascend.Dune
