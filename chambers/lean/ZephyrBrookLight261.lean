import ZephyrBrookMixed261
import ZephyrBrookForce261
import AscendDuneRillWeak261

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
variable {c : Params} {z : Plane} 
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

namespace Brook
open Stream.Rill
variable {t:ℝ}
theorem clean (h:Air c) (hc:¬circuit (model c)) (hn:Arch.NoUpper c):Hopf.Clean (model c) (vertex c):=by
  have hr:=h.toGood.rest h.level
  have he:=h.toGood.simple h.level hc (fun _ hx=>(hn _ hx).elim) h.top.lower
  refine ⟨he.zero,he.positive,he.trace,he.simple,he.infinite,he.nocircuit,?_,he.only⟩
  intro z T hT
  have hg:=hT.projects
  rw [model_field] at hg
  obtain ⟨m,hm,hs⟩:=Basin.encloses hg
  have hy:=h.top hg
  have hp:0<m.2:=by
    obtain ⟨r,_,_,hv⟩:=launches hg hs
    have :=hy (hv true)
    simpa [upperHalfPlane,launch] using this
  rw [h.toSun.upper_eq h.pure (m:=vertex c) hr.pos hr.zero hp hm] at hs
  obtain ⟨u,_,hu,he⟩:=launches hg hs
  exact hn _ ⟨hr.zero,hr.pos,disk_return hg hs hr.zero (horiz c) hu (he true) _ ⟨hu,le_rfl⟩,
    periodic_fixed hg hs hr.zero (horiz c) hu (he true)⟩

theorem pos_first (w:Rest p) (hs:0<Ascend.score p):0<Chambers.Hopf.first (model p) (vertex p):=
  pos_of_mul_pos_right (w.first.trans_gt (mul_pos w.pos hs)) (pow_nonneg w.freq_pos.le _)
structure Light (p:Params):Prop extends Air p where
  bright:0<Ascend.score p
  calm:¬circuit (model p)
  empty:Arch.NoUpper p
namespace Light
variable (h:Light p)
include h
theorem here:Nurture 1 true (codeP p):=by
  have hg:Good (param (codeP p)):=by simpa using h.toGood
  apply hg.parent h.toAir.height (by simpa using clean h.toAir h.calm h.empty)
  simpa [sign] using pos_first (h.toGood.rest h.level) h.bright
end Light

theorem pale (h:Air p) (hb:0<Ascend.score p) (hm:Bautin.Sky.Mismatch p):Light p:=by
  refine ⟨h,hb,h.calm hm,?_⟩
  intro x hx
  exact Equal.no_period h.toSun h.away h.pure hm h.rear_free hx.periodic

open Arch.Arc.Loom (Scene)
theorem inner (h:Air p) (hv:0<Ascend.score p) (hx:0<x):
    ∃y∈Ioo 0 x,0<Δ p (vertex p) y:=by
  have r:=h.toGood.rest h.level
  exact Basin.positive_test ((evalu ..).symm.trans r.zero) ((trace ..).symm.trans r.weak)
    ((determinant ..).symm.trans_gt r.positive) (pos_first r hv) hx
theorem air_scene (h:Air p):Nonempty (Scene p (vertex p)):=
  Arch.Arc.Loom.scene h.toSun h.pos (h.toGood.rest h.level).zero (h.toGood.rest h.level).positive
theorem shallow (h:Backing 1 true p m z) (hs:Duets.Span p m x y) (hd:x<y) (hx:0<Δ p m x):0<Δ p m y:=by
  by_contra! hn
  obtain ⟨r,hr,he,hv⟩:=find_cross false (f:=Δ p m) hd
    (fun y hy=>((hs y hy).regular h.zero).1.sub analyticAt_id) ⟨hx.le,hn⟩
  have hu:Cross p m r:=⟨h.zero,h.up,hs _ hr,sub_eq_zero.mp he⟩
  obtain ⟨u,hh,hq⟩:=h.rises
  exact (hq _ (h.toGlass.ones hh hu).le hu).not_ge hv

end Brook

end Zephyr
end Chambers.Ascend.Dune
