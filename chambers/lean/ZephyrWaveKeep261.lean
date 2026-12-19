import ZephyrWaveWindow261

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
open Braid (Facet)
open Arch.Arc.Loom (Fold Window)
variable {a:Scene p m}
theorem root (k:Fold a x) (h:Facet p m x):
    ∀ᶠv:Arch.Arc.Loom.Pair in 𝓝 (codeP p,x),∀m,Stone f (param v.1) m v.2→k.value v.1=0:=by
  have hv:=a.reg h.toSun h.edge.ray h.edge.zero
  have he:0<(a.mark (codeP p)).2:=a.point.symm ▸ h.edge.pos
  filter_upwards [k.unique,hv.1.eventually_analyticAt,continuousAt_fst.eventually a.solved,
    continuousAt_fst.eventually (a.smooth.continuousAt.snd.eventually_mem (Ioi_mem_nhds he))] with v hK hA hz hu b hB
  have ht:=hB.toGood
  have he:=ht.toSun.upper_eq ht.pure hu hz hB.hit.pos hB.hit.zero
  subst b
  have hh:=hK ((a.slope_eq hA.differentiableAt).symm.trans hB.flat)
  change Δ (param v.1) (a.mark v.1) (k.turn v.1)=0
  rw [hh]
  exact sub_eq_zero.mpr hB.hit.fix

theorem NearStone.under (hh:NearStone f p x) (k:Fold a x) (h:Facet p m x):Left f k.value (codeP p):=by
  have hd:=axis_neg (Braid.regular k h) (Braid.passes k h)
  have hT:∃ᶠw in 𝓝 (codeP p),Left f k.value w:=by
    intro hn
    obtain ⟨v,⟨m,hm⟩,he,hv,hN⟩:=(hh.and_eventually ((root k h).and
      (continuousAt_fst.eventually (hd.and hn)))).exists
    have hq:=hv (he m hm)
    rw [←Shelf.record v.1] at hq hN
    exact hN (hm.underneath hq)
  exact (closed_left f k.value).mem_of_frequently_of_tendsto hT tendsto_id
theorem promote (h:Facet p m x) (hc:¬circuit (model p)) (hu:Alone p m x) (ht:NearStone f p x):
    ∀ᶠv:Arch.Arc.Loom.Pair in 𝓝 (codeP p,x),∀b,Facet (param v.1) b v.2→Stone f (param v.1) b v.2:=by
  obtain ⟨a⟩:=Arch.Arc.Loom.scene h.toSun h.edge.pos h.edge.zero (good_det (enclosed_good h.edge.surrounds h.edge.zero))
  obtain ⟨k⟩:=Braid.fold h a
  have he:Still (param (codeP p)) (a.mark (codeP p)):=by simpa [a.point] using (show Still p m from ⟨h.toGood,hc,h.edge.zero,h.edge.pos⟩)
  have hv:=ht.under k h
  have hp:=prior (window k h hc hu hv.touch) hv (Braid.passes k h)
  filter_upwards [Braid.root k h,continuousAt_fst.eventually hp,
    continuousAt_fst.eventually (he.near a.smooth.continuousAt),continuousAt_fst.eventually a.solved] with v hr hv hh he m hg
  exact ⟨hg.toGood,hg.small,(hh he).safe,hg.cold,hg.edge,hg.flat,hv (hr m hg)⟩
theorem remains (h:Facet p m x) (hc:¬circuit (model p)) (hu:Alone p m x) (ht:NearStone f p x):Stone f p m x:=by
  have he:Facet (param (codeP p)) m x:=by simpa using h
  simpa using (promote h hc hu ht).self_of_nhds m he
end Tidepool

end Zephyr
end Chambers.Ascend.Dune
