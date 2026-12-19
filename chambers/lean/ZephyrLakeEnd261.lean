import ZephyrLakeRoad261
import ZephyrLakeBase261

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

namespace Lake
theorem mark_closed : IsClosed {v:Shelf.Site|Touch 1 true f v}:=by
  have he:{v:Shelf.Site|Touch 1 true f v}=closure {w|Stays 1 true f (param w)}:=by
    ext w;exact mem_closure_iff_frequently.symm
  rw [he];exact isClosed_closure
theorem home (h:Air p) (ha:low p p.A) (hv:0≤Ascend.score p) (ht:Touch 1 true f (codeP p)):Home f:=by
  by_contra hn
  let s:=site p '' area p
  have hk:codeP p∈s:=slot h.toGood h.level rfl rfl ha
  have hall (v:Shelf.Site) (hv:v∈s):Air (param v)∧low (param v) (param v).A:=by
    obtain ⟨z,hz,rfl⟩:=hv
    exact ⟨air h.toSun h.angle hz,hz.2.2.1⟩
  let t (v:Shelf.Site):=Touch 1 true f v∧0≤Ascend.score (param v)
  have hs:∀v∈s,t v:=by
    apply transport (road h.toSun) hk (show t (codeP p) from ⟨ht,by rwa [Shelf.recover]⟩)
    intro v hV
    obtain ⟨k,hk⟩:=hall _ hV
    by_cases hc:Touch 1 true f v
    swap
    · filter_upwards [(mark_closed (f:=f)).isOpen_compl.mem_nhds hc] with x hx _
      exact iff_of_false (fun he=>hx he.1) (fun he=>hc he.1)
    have he:Ascend.score (param v)≠0:=by
      intro hz
      exact hn (Lane.home k.toGood (seed k hk hz) (by simpa only [Shelf.record] using hc))
    have hr:=score_reg k.toSun
    rcases he.lt_or_gt with he|he
    · filter_upwards [hr.eventually_mem (Iio_mem_nhds he)] with x hx _
      exact iff_of_false (fun h=>not_le_of_gt hx h.2) (fun h=>he.not_ge h.2)
    have hd:Safe (param v):=hk.imp_right Or.inl
    have hN: Nurture 1 true v:=(k.continues (k.calm (miss k hk he.le)) hd).2 hc
    filter_upwards [hr.eventually_mem (Ioi_mem_nhds he),hc.keep hN] with w hw hT hS
    have hz: w.2.2.2=0:=by simpa only [Shelf.record] using (hall _ hS).1.height
    exact iff_of_true ⟨hT hz,le_of_lt hw⟩ ⟨hc,he.le⟩
  have hE:=Stream.Rill.seed h.toSun h.angle (Stream.Rill.between h.toSun)
  have hG:Good (Stream.Rill.point p (Stream.Rill.center p)):=(Stream.Rill.trunk h.toSun h.angle).toGood
  have hm:codeP (Stream.Rill.point p (Stream.Rill.center p))∈s:=slot hG hE.pole rfl rfl (.inr hE.size)
  exact hn (Lane.home hG hE (hs _ hm).1)
end Lake

end Zephyr
end Chambers.Ascend.Dune
