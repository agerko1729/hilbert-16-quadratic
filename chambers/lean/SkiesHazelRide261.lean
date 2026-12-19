import SkiesHazelNear261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Hazel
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

open Holly (Span Vessel Band Touch)
open Ash.March (matchAt)
open Basin.Peak (tail tail_le)
open Motion (col col_reg)
open Willow (Center)
variable {a:Data→Plane} {q k:Data}
local notation "Solo" => Holly.Alone
open Willow (Ready alone_ready zone Fix fix)
variable {D:View→ℝ}

abbrev Run:=View×ℝ
structure Ride (p:Params) (x:ℝ) (k:Data) where
  F:Run→Data
  smooth:ContDiffAt ℝ 2 F (site p x,0)
  starts:∀ᶠz in 𝓝 (site p x),F (z,0)=z.2
  rate:HasDerivAt (fun t=>F (site p x,t)) k 0
namespace Ride
variable (h:Ride p x k)
def speed (z:Run):=fderiv ℝ h.F z (0,1)
def line (z:View) (t:ℝ):=fitP p (h.F (z,t))
def mark (a:Data→Plane) (z:View) (t:ℝ):=a (h.F (z,t))
include h
theorem start:h.F (site p x,0)=loadP p:=h.starts.self_of_nhds
theorem motion {z:Run} (hs:DifferentiableAt ℝ h.F z):HasDerivAt (fun s=>h.F (z.1,s)) (h.speed z) z.2:=
  hs.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_const _ z.1).prodMk (hasDerivAt_id' _))
theorem initial:h.speed (site p x,0)=k:=(h.motion (h.smooth.differentiableAt (by norm_num))).unique h.rate
theorem ct:ContinuousAt h.speed (site p x,0):=
  (show ContDiffAt ℝ 1 _ _ from h.smooth.fderiv_right (by norm_num)).continuousAt.clm_apply continuousAt_const
theorem limit:Tendsto h.F (𝓝 (site p x,0)) (𝓝 (loadP p)):=h.start ▸ h.smooth.continuousAt.tendsto
theorem shift (hg:Good p y k) (hu:Band (dock v p) p (a (loadP p))) (hs:AnalyticAt ℝ a (loadP p))
    (he:∀ᶠq in 𝓝 (loadP p),(fitP p q).field.eval (a q)=0):
    ∀ᶠw in 𝓝 (site p x,0),0≤(fitP p (h.F w)).α→Holly.Move (dock v (fitP p (h.F w))) (h.line w.1) (h.mark a w.1) w.2:=by
  have ht:Tendsto h.speed (𝓝 (site p x,0)) (𝓝 k):=by have hz:=h.ct.tendsto;rw [h.initial] at hz;exact hz
  filter_upwards [(h.limit.prodMk_nhds ht).eventually hg.wind,ht.fst_nhds.eventually_const_lt hg.high,
    h.limit.eventually (openBand hu hs.continuousAt he),h.limit.eventually hs.eventually_analyticAt,
    h.smooth.eventually (by norm_num)] with w hC hA hB hm hW ha
  have hB:=hB ha
  have hr:=h.motion (hW.differentiableAt (by norm_num))
  have hd:Track (h.line w.1) (h.speed w) w.2:=⟨fun _=>rfl,hA.ne',hr.fst,hr.snd.fst,hr.snd.snd.fst,hr.snd.snd.snd⟩
  have hm:ContinuousAt (h.mark a w.1) w.2:=hm.continuousAt.comp (f:=fun s=>h.F (w.1,s)) hr.continuousAt
  have hc:Continuous (fun u:Data=>model (fitP p u)):=by
    apply continuous_pi;intro i;fin_cases i <;>simp [model,fitP,Basin.form,pack] <;> fun_prop
  exact ⟨hB,(hc.continuousAt.comp hr.continuousAt |>.prodMk hm),avoid hd hm hB.toVessel (hC hB.span)⟩
end Ride
end Chambers.Skies.Median.Haven.Hazel