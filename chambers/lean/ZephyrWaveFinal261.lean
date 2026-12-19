import ZephyrWaveShoot261
import ZephyrWaveRun261
import ZephyrWaveStart261
import ZephyrFolds261
import ZephyrCoveEnd261
import AscendDuneKnobEnd261
import AscendDuneDirectionBounds261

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
variable {p:Params} {s w:ℝ}

namespace Tidepool
open Stream (P)
open Stream.Rill
open Arch.Arc.Loom (Scene)
open Slope (Peak)
open Slope.Ridge (pay)
variable {u d:Base} {t e T:ℝ} {i:Plane}
theorem overtake {b:Dike.Grid c} (he:Buffer c b.T e) (hl:c.A≤u.1)
    (hs:Approach f b e u x) (w:Bay (Stream.Rill.body c u) m) (a:Basin.Area (Stream.Rill.body c u))
    (hx:Cross (Stream.Rill.body c u) m x) (ht:(Stream.Rill.body c u).field.trace m<0) (hm:¬Home f):
    ∃v∈hill f b e,u.1<v.1:=by
  let p:=Stream.Rill.body c u
  obtain ⟨z⟩:=Arch.Arc.Loom.scene w.region w.upper w.zero w.positive
  have hd:=hs.stone.stable z w.region hx
  have hb:=hs.stone.low z w.region hx
  have hk:Peak p:=(rules w.region a hx ht hd.le).2
  have hg:Good p:=by
    apply Braid.good w.region a
    rcases lt_or_ge p.A b.T with ha|ha
    · exact (hs.soft w.region).exit w.region he.step ha
    exact (away (e:=e) hk b rfl rfl hx hd.le ha).exit w.region he.step.le
  by_cases hC:circuit (model p)
  swap;exact shoot ⟨hg,a,hC,ht,hx,hd,hb⟩ z hs he hm hl
  have h:Braid.Facet p m x:=⟨hg,a,ht,hx,hd,mixed_falls hg a hx hd ht hC hb⟩
  obtain ⟨k⟩:=Braid.fold h z
  obtain ⟨r⟩:=Arch.Arc.Loom.road (Braid.regular k h) (Braid.passes k h).ne'
  obtain ⟨v,hv,y,t,hy⟩:=Ridge.outrun r rfl h hs he
  exact ⟨v,⟨t,y,hy,hl.trans hv.1.le,hv.2.2.valid,hv.2.1.soft⟩,hv.1⟩

/-- A bounded sequence of accessible returns cannot terminate at positive radius
without either reaching the target or increasing the first coordinate. -/
theorem obstacle (h:Obstacle f):Home f:=by
  by_contra hn
  obtain ⟨c,m,x,hc⟩:=start_obstacle h hn
  obtain ⟨b,hb⟩:=Dike.prepare hc.peak hc.shell.short
  obtain ⟨e,he,hi⟩:=setup hc.toGood b.Tpos hc.peak.angle
  have h₀:(hill f b e).Nonempty:=by
    refine ⟨Stream.Rill.read c,x,m,?_⟩
    rw [body_read hc.toSun]
    exact ⟨hc,le_rfl,hb.valid,hi.soft⟩
  obtain ⟨u,hu,hl,hM⟩:=highest h₀
  obtain ⟨m,x,hS,hB,hA,hZ|hZ⟩:=summit hu hl
  · exact hn (weak_home he hS hB hA hZ.2 (.inl hZ.1))
  rcases (cool_mark hB hA).lt_or_eq with ht|ht
  · obtain ⟨v,hv,hgt⟩:=overtake he hl hS hB hA hZ ht hn
    exact hgt.not_ge (hM v hv)
  exact hn (weak_home he hS hB hA ht (.inr hZ))
theorem crosses:Crossing 1 true:=by
  intro c h ht
  exact (Zephyr.reduction h ht).elim Cove.weak obstacle
/-- One cycle, three directions at infinity, two finite nonsaddles. -/
theorem single:Last.tally 1 2 0≤2:=single_reduction Arch.ordered crosses
end Tidepool

end Zephyr
end Chambers.Ascend.Dune
