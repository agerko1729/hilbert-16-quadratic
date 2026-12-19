import ZephyrKeyStep261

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

theorem arrive_tie (h:Arrives 1 true false f v) (hp:Sun (param v)) (hM:Moor v) (hs:Safe (param v))
    (hK:∃ᶠ w in 𝓝 v,(param w).θ=0∧Rig 1 true (param w)):Home f:=by
  have hw:=h.united hp (sustain hM hs)
  obtain ⟨w,⟨he,hg⟩,hu⟩:=(hK.and_eventually (eventually_eventually_nhds.mpr hw)).exists
  have hc:Touch 1 true f w:=by
    have ht:Tendsto (Dune.move w) (𝓝 0) (𝓝 w):=by
      have hC:Continuous (Dune.move w):=by unfold Dune.move;fun_prop
      simpa using hC.tendsto 0
    apply ht.frequently
    refine ((Sheet.sign_freq false).and_eventually (ht.eventually hu)).mono ?_
    rintro t ⟨ht,hk⟩
    apply hk
    refine ⟨hg.height,?_⟩
    rwa [move_angle,he,zero_add]
  obtain ⟨d,hd,hh⟩:=hg.bias he true
  exact ⟨d,⟨hd.1,(Stays.limit hg hc).2.trans hd.2⟩,hh⟩

namespace Lane
theorem home (hg:Good p) (h:Stream.Rill.Seed p) (hh:Touch 1 true f (codeP p)):Home f:=by
  have ha:Arrives 1 true false f key:=by
    intro hn
    obtain ⟨w,hw,hN⟩:=(freq.and_eventually (eventually_eventually_nhds.mpr hn)).exists
    have hu:Touch 1 true f w:=by simpa only [Shelf.record] using connect hg h hh hw.2 hw.1
    exact hu.arrives (e:=false) hw.2.toSun hw.1.angle hN
  have h:=Sheet.tip false
  have he:param key=Equal.pair false:=Shelf.recover _
  have hv:¬circuit (model (param key)):=by
    rw [he]
    intro hc
    have hl:=Equal.level false
    rcases hl.toSun.emits (Equal.pure false) hc with ht|ht <;> obtain ⟨u⟩:=ht
    · exact Wing.impossible u hl.range (Equal.mismatch false)
    exact Wing.impossible u hl.toSun.flip.range hl.down_miss
  exact arrive_tie ha h.good.toSun (ha.touch.berth h.good h.height hv h.tie.le)
    (.inl (by rw [he];norm_num [Equal.pair])) keys
end Lane

end Zephyr
end Chambers.Ascend.Dune
