import AscendDuneRoll261
import AscendDuneWide261
import AscendDuneEnclosure261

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

namespace Sail
open Equal (Level Sound)
open Shelf (room grade)
open Bautin.Sky.Press (V)
variable {a r s t:ℝ}
open Breakwater (reg wheel steer equalize rock roll excludes Wall)
theorem exclusion (h:Level c) (hw:Wall c): ¬circuit (model c):=by
  intro hn
  rcases h.toSun.emits (rock h hw).pure hn with hu|hu
  · exact excludes h hw hu.some
  exact Wing.impossible hu.some (c.flipped_range h.toSun.range) h.down_miss

theorem Anchor.overpass (h:Anchor f v) (hw:Wall (param v))
    (hx:(param v).q≤x) (hy:x<1):Anchor f (wheel (param v) x):=by
  let c:=param v
  have hv:=h.level
  have hm:Anchor f (wheel c c.q):=by rw [Breakwater.root hv h.good,Shelf.record];exact h
  have hp {s} (hs:s∈Icc c.q x):s∈Ioo (0:ℝ) 1:=⟨hv.left.trans_le hs.1,hs.2.trans_lt hy⟩
  apply Duets.forever (Q:=fun t=>Anchor f (wheel c t)) hm _ _ x ⟨hx,le_rfl⟩
  · intro t ht hk
    filter_upwards [(Breakwater.reg (hp ht)).eventually hk.near] with s hs he
    exact hs rfl (equalize hv (hp he)).1.tie
  intro t ht hs
  have hu:=hp (Ioc_subset_Icc_self ht)
  have hl:=(equalize hv hu).1
  have hr:=roll hv hw ht.1.le hu.2
  have hk:=arrived_left ht.1 (Breakwater.reg hu) (fun r hr=>(hs r hr).visits)
  exact ⟨hk,hl.tie,hk.touch.berth (rock hl hr) rfl (exclusion hl hr) hl.tie.le⟩

theorem Anchor.divide (h:Anchor f v) (hu:Balance.u (param v)=0) : Balance.Home true f := by
  let c:=param v
  have hp:=h.level
  have ht:Tendsto (wheel c) (𝓝 c.q) (𝓝 v) := by
    have hr:ContinuousAt (wheel c) c.q:=Breakwater.reg ⟨hp.left,hp.right⟩
    simpa only [c,Breakwater.root hp h.good,Shelf.record] using hr.tendsto
  obtain ⟨q,hq,hh⟩:=((show ∀ᶠq in 𝓝[>] c.q,q∈Ioo c.q 1 from Ioo_mem_nhdsGT hp.right).and
    ((ht.eventually h.near).filter_mono nhdsWithin_le_nhds)).exists
  apply (hh rfl (equalize hp ⟨hp.left.trans hq.1,hq.2⟩).1.tie).down
  change 3*(1-q)-2<0
  change 3*(1-c.q)-2=0 at hu
  linarith only [hu,hq.1]

theorem Anchor.home (h:Anchor f v) : Balance.Home true f := by
  rcases lt_trichotomy (Balance.u (param v)) 0 with hu|hu|hu
  · exact h.down hu
  · exact h.divide hu
  obtain ⟨a,ha,hw⟩:=((eventually_gt_atTop (param v).A).and (Breakwater.wide h.level hu)).exists
  have hx: (param v).q≤1/2:=by unfold Balance.u Params.k at hu;linarith only [hu]
  have hk:=(h.up hu ha).overpass hw (x:=1/2) hx (by norm_num)
  apply hk.down
  change 3*(1-1/2)-2<0
  norm_num
theorem lower (h:Rig 1 true c) (ht:c.θ<0) : Balance.Home true (model c) :=
  (start_anchor h ht).choose_spec.home

theorem ordered : Ordered 1 true true:=fun _ _ h k ht hu=>(lower h ht).same (lower k hu)
end Sail
end Chambers.Ascend.Dune
