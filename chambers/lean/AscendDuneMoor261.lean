import AscendDuneDockOne261
import AscendDuneQuadrant261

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

def Moor (v : Shelf.Site) :=
  ∃R,Dock (param v) (vertex (param v)) R ∧ v.2.2.2=0
theorem Moor.sustains (h : Moor v) : Sustains 1 true true v := by
  obtain ⟨R,h,hv⟩ := h
  have hr := h.toGood.sheet hv
  obtain ⟨a,ha,hu,hz,_⟩ := Shelf.branch h.left h.upper h.zero hr.positive
  have ht := hr.weak
  rw [←ha] at h ht
  filter_upwards [h.near hu ht,hz] with w hh hz hg
  have hd := hh hz
  have he := hg.1
  rw [←Shelf.height_form,←height_eq hd.toSun.range] at he
  exact hd.rig (hd.toGood.heat hd.upper hd.zero he) hg.2

theorem Touch.moor (h : Touch 1 true f v) (hs : Good (param v)) (hv : v.2.2.2=0)
    (hn : ¬circuit (model (param v))) (ht : Top (param v)) : Moor v := by
  have ha := hs.sheet hv
  obtain ⟨w⟩ := hs.tide ha.pos ha.zero h.rig
  obtain ⟨R,hR⟩ := w.docked ⟨hs,hn,ha.zero,ha.pos⟩ ha.weak ht
  exact ⟨_,hR,hv⟩

theorem arrives_cell {e : Bool} (hv : v.2.2.2=0) (ht : side e (param v).θ) :
    ∃ᶠ w in 𝓝 v,w∈cell b e := by
  intro hn
  obtain ⟨t,h,hz⟩ := ((Sheet.sign_freq b).and_eventually ((Sheet.lift_reg hv).eventually hn)).exists
  exact hz ⟨h,ht⟩

theorem Arrives.keep {e : Bool} (h : Arrives n b e f v) (hp : Sun (param v))
    (hs : Sustains n b e v) :
    ∀ᶠ w in 𝓝 v,w.2.2.2=0 → side e (param w).θ → Arrives n b e f w := by
  filter_upwards [eventually_eventually_nhds.mpr (h.united hp hs)] with w hw hv ht
  exact ((arrives_cell hv ht).and_eventually hw).mono fun _ ha=>⟨ha.1,ha.2 ha.1⟩

end Chambers.Ascend.Dune
