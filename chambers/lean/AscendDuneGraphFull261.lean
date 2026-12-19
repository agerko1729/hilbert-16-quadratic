import AscendDuneGraphCut261
import AscendDuneShoreline261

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
namespace Stream.Graph
open Bautin.Sky (Lee off dip res)
variable {t l s:ℝ}
local notation "dip" => Bautin.Sky.dip

theorem reached (h:Land f c) (ht:0<c.θ) (he:c.α=0) (hh:hi c<0):Goal f:=by
  have hw:Wide c:=⟨h.good.rest he,q_bound h ht hh,hh⟩
  have h₀:Land f (slide c 0):=by rwa [Slide.initial]
  have hz:Land f (slide c c.θ):=by
    apply h₀.path ht (fun _ _=>(Slide.route c).continuousAt)
    · intro s hs
      obtain ⟨hu,hv,_⟩:=Slide.moved h hw hs
      exact ⟨hu,hv⟩
    · intro s hs
      rw [Slide.direction];exact sub_pos.mpr hs.2
    rintro s hs hu ⟨u⟩
    apply breach (f:=f) u (Slide.moved h hw (Ioc_subset_Icc_self hs)).2.2
    filter_upwards [Ioo_mem_nhdsLT (neg_neg_of_pos hs.1)] with t ht
    have hv:s+t∈Ico 0 s:=⟨by linarith only [ht.1],by linarith only [ht.2]⟩
    rw [Slide.again,Slide.direction]
    exact ⟨hu _ hv,sub_pos.mpr (hv.2.trans_le hs.2)⟩
  exact hz.cross (by rw [Slide.direction,sub_self])
end Stream.Graph

end Chambers.Ascend.Dune
