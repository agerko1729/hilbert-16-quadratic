import AscendDuneBalance261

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

namespace Balance
open FourCycles.Saddle (F J)
theorem strict (h:Sun c) (hb:Stable c b) (hx:0<x) (hy:x<y) :
    (-sign b)*tilt c x<(-sign b)*tilt c y := by
  let T:=fun x=>(-sign b)*tilt c x
  have hs {l r} (hl:0<l) (hr:l<r) (hm:m₀ c∉Ioo l r) : T l<T r := by
    have hd {z} (hz:0<z) := (velocity h hz).const_mul (-sign b)
    have hf : StrictMonoOn T (Icc l r) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun z hz=>(hd (hl.trans_le hz.1)).continuousAt.continuousWithinAt)
      intro z hz
      rw [interior_Icc] at hz
      rw [(hd (hl.trans hz.1)).deriv]
      exact signed h hb (hl.trans hz.1) (fun he=>hm (he ▸ hz))
    exact hf (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr
  by_cases hp:m₀ c∈Ioo x y
  · exact (hs hx hp.1 (fun hn=>hn.2.false)).trans (hs (valid h) hp.2 (fun hn=>hn.1.false))
  exact hs hx hy hp

theorem miss (h:Equal.Level c) (hb:Stable c b) : Bautin.Sky.Mismatch c := by
  apply h.upper_miss
  intro l r hl hr hf hj
  have hv:=strict h.toSun hb hl hr
  unfold tilt at hv
  rw [hf,hj] at hv
  exact hv.false
end Balance
end Chambers.Ascend.Dune
