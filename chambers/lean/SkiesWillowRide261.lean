import SkiesWillowNear261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Willow
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)
open Larch (Bank Proper Sap Grove)

variable {m:Plane} {I J L R:ℝ}
open FourCycles FourCycles.One.Stable
open FourCycles.Confinement (disk_return horiz)
open Vale (Core Under)

variable {b:ℝ}

open Sycamore (Twin Plot Banked Pass)
variable {g:ℝ→Params} {t s:ℝ} {n:ℝ→Plane}

variable {r u:ℝ}

variable {d:ℝ}

open Sycamore (Tile match_fit)

open Basin.Peak (tail tail_le)
open Motion (col col_reg)
open Joint (loc)

open Holly (Touch Drift Below Alone Span Vessel Band Ticket Top)
open Juniper (Good)
open Motion (Q)
variable {a:Base→Plane} {q k:Base} {D:Point→ℝ}

abbrev Run:=Point×ℝ
structure Ride (p:Params) (x:ℝ) (k:Base) where
  F:Run→Base
  smooth:ContDiffAt ℝ 2 F (loc p x,0)
  starts:∀ᶠz in 𝓝 (loc p x),F (z,0)=z.2
  rate:HasDerivAt (fun t=>F (loc p x,t)) k 0
namespace Ride
variable (h:Ride p x k)
def speed (z:Run):=fderiv ℝ h.F z (0,1)
def line (z:Point) (t:ℝ):=fit p (h.F (z,t))
def mark (a:Base→Plane) (z:Point) (t:ℝ):=a (h.F (z,t))
include h
theorem start:h.F (loc p x,0)=base p:=h.starts.self_of_nhds
theorem motion {z:Run} (hs:DifferentiableAt ℝ h.F z):HasDerivAt (fun s=>h.F (z.1,s)) (h.speed z) z.2:=
  hs.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_const _ z.1).prodMk (hasDerivAt_id' _))
theorem initial:h.speed (loc p x,0)=k:=(h.motion (h.smooth.differentiableAt (by norm_num))).unique h.rate
theorem ct:ContinuousAt h.speed (loc p x,0):=
  (show ContDiffAt ℝ 1 _ _ from h.smooth.fderiv_right (by norm_num)).continuousAt.clm_apply continuousAt_const
theorem limit:Tendsto h.F (𝓝 (loc p x,0)) (𝓝 (base p)):=h.start ▸ h.smooth.continuousAt.tendsto
theorem shift (hg:Good p y k) (hu:Band v p (a (base p))) (hs:AnalyticAt ℝ a (base p))
    (he:∀ᶠq in 𝓝 (base p),(fit p q).field.eval (a q)=0):
    ∀ᶠw in 𝓝 (loc p x,0),0≤(fit p (h.F w)).α→Holly.Move v (h.line w.1) (h.mark a w.1) w.2:=by
  have ht:Tendsto h.speed (𝓝 (loc p x,0)) (𝓝 k):=by have hz:=h.ct.tendsto;rw [h.initial] at hz;exact hz
  filter_upwards [(h.limit.prodMk_nhds ht).eventually hg.wind,ht.fst_nhds.eventually_const_lt hg.up,
    h.limit.eventually (openBand hu hs.continuousAt he),h.limit.eventually hs.eventually_analyticAt,
    h.smooth.eventually (by norm_num)] with w hC hA hB hm hW ha
  have hB:=hB ha
  have hr:=h.motion (hW.differentiableAt (by norm_num))
  have hd:Dune.Course.Track (h.line w.1) (h.speed w) 1 w.2:=by
    refine ⟨fun _=>rfl,fun _=>rfl,hA.ne',zero_lt_one,?_,?_,?_⟩
    · rw [one_mul];exact hr.fst
    · rw [one_mul];exact hr.snd.fst
    rw [one_mul];exact hr.snd.snd
  have hm:ContinuousAt (h.mark a w.1) w.2:=hm.continuousAt.comp (f:=fun s=>h.F (w.1,s)) hr.continuousAt
  exact ⟨hB,((fit_cont p).continuousAt.comp hr.continuousAt |>.prodMk hm),Holly.avoid hd hm hB.toVessel (hC hB.span)⟩
end Ride
end Chambers.Skies.Median.Haven.Willow