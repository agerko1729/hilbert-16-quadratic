import AscendDuneTerrain261
import AscendDuneUnder261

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

namespace Stream.Lowland
variable {t s l:ℝ}
variable (h:Initial c s)

namespace Initial
include h
theorem cross (hx:0<x) (hy:x<y) (hz:y≤s) {a:ℝ} (ha:a∈Icc (c.C-c.θ) c.C) (hh:a≤C c s x):
    a<C c s y:=by
  let f:=fun v=>C c s v-a
  have hu (v) (hv:v∈Icc x y):v∈Ioc 0 s:=⟨hx.trans_le hv.1,hv.2.trans hz⟩
  have hd (v) (hv:v∈Icc x y):HasDerivAt f (CD c s v) v:=(h.curveD (hu v hv)).sub_const a
  have hw (v) (hv:v∈Icc x y) (he:f v=0):0<deriv f v:=by
    rw [(hd v hv).deriv];apply h.rise (hu v hv)
    rwa [sub_eq_zero.mp he]
  have hg:=Excursion.upcross hy (fun v hv=>(hd v hv).differentiableAt) hw (sub_nonneg.mpr hh)
  exact sub_pos.mp hg
theorem time (ht:0<c.θ) : ∃t∈Ioo 0 s,C c s t=c.C-c.θ:=by
  obtain ⟨x,hx,he⟩:=h.early (c.C-c.θ)
  have hc:ContinuousOn (C c s) (Icc x s):=fun v hv=>
    (h.curveD ⟨hx.1.trans_le hv.1,hv.2⟩).continuousAt.continuousWithinAt
  have hh:c.C-c.θ<C c s s:=by rw [h.firstC];linarith only [ht]
  obtain ⟨t,ht,he⟩:=intermediate_value_Icc hx.2.le hc ⟨he.le,hh.le⟩
  exact ⟨t,⟨hx.1.trans_le ht.1,ht.2.lt_of_ne (fun e=>hh.ne' (e ▸ he))⟩,he⟩
theorem rangeC (ht:0<c.θ) (hx:t∈Ioo 0 s) (hr:C c s t=c.C-c.θ) (hy:y∈Icc t s) :
    C c s y∈Icc (c.C-c.θ) c.C ∧ (t<y → c.C-c.θ<C c s y):=by
  have he:=sub_le_self c.C ht.le
  have hu:t<y→c.C-c.θ<C c s y:=fun hh=>h.cross hx.1 hh hy.2 ⟨le_rfl,he⟩ hr.ge
  refine ⟨⟨hy.1.eq_or_lt.elim (fun e=>e ▸ hr.ge) (fun hh=>(hu hh).le),?_⟩,hu⟩
  rcases hy.2.eq_or_lt with rfl|hh
  · exact h.firstC.le
  by_contra! hn
  exact (h.cross (hx.1.trans_le hy.1) hh le_rfl ⟨he,le_rfl⟩ hn.le).ne' h.firstC
end Initial
end Stream.Lowland

end Chambers.Ascend.Dune
