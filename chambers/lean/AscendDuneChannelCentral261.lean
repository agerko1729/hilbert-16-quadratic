import AscendDuneChannelLine261
import AscendDuneChannelStart261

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

namespace Channel
open Dune.Stream (lo hi)
open Bautin.Sky (Mismatch)
variable {t:ℝ}

theorem coax (h:Good c) (ht:c.θ<0) (hs:0<c.R c.A) (he:¬circuit (model c))
    (hh:∀m:Plane,0<m.2→c.field.eval m=0→0<c.field.trace m→Hard c m)
    (hl:LowerHard c) (hx:Touch n false f (codeP c)): Rig n false c:=by
  obtain ⟨m,hz,hy⟩:=Duets.find_zero (h.toSun.large ht)
  have hb:0<c.field.trace m:=h.heat (b:=false) hy hz hs
  have hv:=h.regular hy hz hb.ne' he (hh _ hy hz hb) hl
  have hg:Good (param (codeP c)):=by simpa
  have k:=hg.known hy (by simpa) hx.rig (by simpa) (by simpa [side])
  simpa using k

theorem central (h:Backing 1 false c m z) (ht:c.θ<0) (hb:Base c)
    (hl:0≤lo c) (hh:0≤hi c) : Balance.Home false (model c):=by
  let g:=fun s=>codeP (turn c s)
  have hr:0<duration c:=duration_pos h
  have hs:Stays 1 false (model c) (param (g 0)):=by
    simp only [g,initial,Shelf.recover]
    exact ⟨⟨_,_,h⟩,Access.from_join (.refl h.live)⟩
  have hp (s:ℝ) (hs:s∈Icc 0 (duration c)):=advance h ht hs ((driven (base h ht) hs).front hl)
  have hv:Touch 1 false (model c) (g (duration c)):=by
    apply touch_end hr hs (fun _ _=>(steady c).continuousAt)
    intro s hs hx
    obtain ⟨hg,hc⟩:=hp _ (Ioo_subset_Icc_self hs)
    simp only [g,Shelf.recover]
    apply coax hg ht (active h.toSun hs.2) hc _ _ hx
    · intro u _ _ hu
      exact front (hg.toSun.large ht) hg.away.le hu hb.low.le hl
    exact back hg ht (driven (base h ht) (Ioo_subset_Icc_self hs)).trace hb.low.le hh
  obtain ⟨hg,hc⟩:=hp _ ⟨hr.le,le_rfl⟩
  exact reach hg (arrives h.toSun) hc ht ⟨hb.low,hb.under⟩ hv
end Channel
end Chambers.Ascend.Dune
