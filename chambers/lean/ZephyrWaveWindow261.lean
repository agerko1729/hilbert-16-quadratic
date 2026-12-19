import ZephyrWaveAxis261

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
def Alone (p:Params) (m:Plane) (x:ℝ):=∀y,Cross p m y→deriv (Δ p m) y=0→y=x
theorem isolate (k:Fold a x) (h:Facet p m x) (hc:¬circuit (model p)) (hu:Alone p m x):
    ∀ᶠw in 𝓝 (codeP p),∀y,Cross (param w) (a.mark w) y→deriv (Δ (param w) (a.mark w)) y=0→k.turn w=y:=by
  apply a.robust (Q:=fun w=>deriv (Δ (param w.1) (a.mark w.1)) w.2=0→k.turn w.1=w.2) ⟨h.toGood,hc,h.edge.zero,h.edge.pos⟩ h.cold.ne
  intro y hy
  have hs:AnalyticAt ℝ a.gap (codeP p,y):=(a.reg h.toSun hy.ray hy.zero).1
  by_cases hz:deriv (Δ p m) y=0
  · have hv:=hu y hy hz
    subst y
    filter_upwards [k.unique,hs.eventually_analyticAt] with w hw hh he
    exact hw ((a.slope_eq hh.differentiableAt).symm.trans he)
  have hd:ContinuousAt a.slope (codeP p,y):=hs.fderiv.continuousAt.clm_apply continuousAt_const
  filter_upwards [hd.eventually_ne ((a.slope_here hs).symm.trans_ne hz),hs.eventually_analyticAt] with w hw hh he
  exact (hw ((a.slope_eq hh.differentiableAt).symm.trans he)).elim
theorem window (k:Fold a x) (h:Facet p m x) (hc:¬circuit (model p)) (hv:Alone p m x)
    (ht:Touch 1 true f (codeP p)):Window 1 true f k.value (codeP p):=by
  refine ⟨ht,Braid.zero k h,Braid.regular k h,(Braid.passes k h).ne',?_⟩
  have he:Still (param (codeP p)) (a.mark (codeP p)):=by simpa [a.point] using (show Still p m from ⟨h.toGood,hc,h.edge.zero,h.edge.pos⟩)
  have hp:Top (param (codeP p)):=by simpa using Braid.top h.toGood h.small
  filter_upwards [he.near a.smooth.continuousAt,he.toGood.top_near hp he.safe,Braid.nearby k h,
    isolate k h hc hv,Braid.visible h a] with w H hT hh hk ⟨hG,_,hy,hz,ht⟩
  constructor
  · intro hg hr
    exact (Duets.regular_cross hr.live (hh hg).edge) (hh hg).flat
  intro hv hc
  have h₀:Hard (param w) (a.mark w):=by
    intro r hr hd
    apply hv
    change Δ (param w) (a.mark w) (k.turn w)=0
    rw [hk _ hr hd];exact sub_eq_zero.mpr hr.fix
  have hw:=hG.regular hy hz ht.ne (H hz).safe h₀ hT.lower
  exact Good.known hG hy hz hc.rig hw ht

end Tidepool

end Zephyr
end Chambers.Ascend.Dune
