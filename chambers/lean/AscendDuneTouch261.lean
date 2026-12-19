import AscendDuneProtect261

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

def Touch (n : ℕ) (b : Bool) (f : Coeff) (v : Shelf.Site) :=
  ∃ᶠ w in 𝓝 v,Stays n b f (param w)
theorem Touch.rig (h : Touch n b f v) : ∃ᶠ w in 𝓝 v,Rig n b (param w) :=
  h.mono fun _ hw=>hw.1

variable {g : ℝ→Shelf.Site} {s t : ℝ}
theorem attached_left (hst : s<t) (hg : ContinuousAt g t)
    (hs : ∀r∈Ico s t,Stays n b f (param (g r))) : Touch n b f (g t) := by
  intro hn
  obtain ⟨r,hr,hh⟩ := ((show ∀ᶠr in 𝓝[<] t,r∈Ioo s t from Ioo_mem_nhdsLT hst).and
    ((hg.eventually hn).filter_mono nhdsWithin_le_nhds)).exists
  exact hh (hs r (Ioo_subset_Ico_self hr))
theorem follow (h : Stays n b f (param (g s))) (hg : ∀r∈Icc s t,ContinuousAt g r)
    (hs : ∀r∈Ioc s t,Touch n b f (g r) → Rig n b (param (g r))) :
    ∀r∈Icc s t,Stays n b f (param (g r)) := by
  apply Duets.forever (Q:=fun r=>Stays n b f (param (g r))) h
  · exact fun _ hr hh=>((hg _ hr).eventually hh.near).mono fun _ hh _=>hh
  intro r hr hh
  have hv := attached_left hr.1 (hg _ (Ioc_subset_Icc_self hr)) hh
  exact Stays.limit (hs r hr hv) hv

theorem touch_end (hst : s<t) (h : Stays n b f (param (g s))) (hg : ∀r∈Icc s t,ContinuousAt g r)
    (hs : ∀r∈Ioo s t,Touch n b f (g r) → Rig n b (param (g r))) :
    Touch n b f (g t) := by
  apply attached_left hst (hg _ ⟨hst.le,le_rfl⟩)
  intro r hr
  exact follow h (fun y hy=>hg y ⟨hy.1,hy.2.trans hr.2.le⟩)
    (fun y hy=>hs y ⟨hy.1,hy.2.trans_lt hr.2⟩) r ⟨hr.1,le_rfl⟩

end Chambers.Ascend.Dune
