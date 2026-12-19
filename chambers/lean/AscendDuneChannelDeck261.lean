import AscendDuneChannelHitch261
import AscendDunePontoon261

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

theorem shelter (h:Good (param v)) (ha:LowerHard (param v)) (hh:Touch n b f v):Top (param v):=by
  intro G hG
  let c:=param v
  obtain ⟨z,hz,hs⟩:=Basin.encloses hG
  rcases (station h.toSun hz).1.lt_or_gt with hy|hy
  swap
  · exact upper_orbit hG hs hz hy
  exfalso
  have hl:=strong_orbit hG hz (horiz _) (h.back hz hy).ne hs
  have hk:1≤(c.field.hyperbolicNest z).encard:=
    one_le_encard_iff_nonempty.mpr ⟨G,hl,ha hG hz hy hs⟩
  obtain ⟨e⟩:=Retention.continuation ((disk_marks _).subset_good ⟨G,hl⟩)
  have hw:=Retention.persists (n:=1) e hk
  have hu:=Affine.physical_params.continuousAt.tendsto.comp (Shelf.works h.left).tendsto
  have hv:=e.continuous.snd.tendsto.comp hu
  rw [e.start] at hv
  obtain ⟨w,⟨m,a,hg⟩,hr,ht⟩:=(hh.rig.and_eventually ((hu.eventually hw).and
    (hv.eventually (Iio_mem_nhds hy)))).exists
  simp only [Function.comp_apply,model_field,Flow.field_coefficients] at hr
  obtain ⟨L,hL⟩:=one_le_encard_iff_nonempty.mp hr
  obtain ⟨r,_,_,hk⟩:=periodic_orbit_mark hL.1.1.1
  have he:=hg.toGlass.only.subset hL.1.1
  change (e.point (Flow.coefficients (field (model (param w))))).2<0 at ht
  rw [model_field] at ht
  rw [hk _ hL.1.2.1 hL.1.2.2,←hk _ he.2.1 he.2.2] at ht
  exact hg.up.not_gt ht
theorem Drag.top (h:Drag f c):Top c:=by
  simpa using shelter (by simpa using h.toGood) (by simpa using h.lower) h.touch
theorem Drag.deck (h:Drag f c) (hy:0<m.2) (he:c.field.eval m=0):∃R,Board c m R:=by
  obtain ⟨z,R,hk,_⟩:=h.touch.pontoon (by simpa using h.toGood) (by simpa using h.safe) (by simpa using h.top)
  rw [Shelf.recover] at hk
  exact ⟨R,h.toSun.upper_eq h.pure hy he hk.upper hk.zero ▸ hk⟩
end Channel
end Chambers.Ascend.Dune
