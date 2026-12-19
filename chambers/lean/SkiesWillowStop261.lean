import SkiesWillowMotion261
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

open Holly (Touch Drift Below Span Vessel Band Ticket Top)
open Juniper (Good)
open Motion (Q)
variable {a:Base→Plane} {q k:Base} {D:Point→ℝ}

local notation "Solo" => Holly.Alone

variable {T:Set ℝ} {G:Set Point}
theorem before (ha:Solo (fit p q) (a q)) (hl:0≤L) (hr:L≤r) (hs:D (L,q)<0)
    (hh:∀t∈Icc L r,Face p a D q t∧¬Cross (fit p q) (a q) t):D (r,q)<0:=by
  by_contra! he
  have hc:ContinuousOn (fun t=>D (t,q)) (Icc L r):=fun t ht=>(sliceD (hh _ ht).1.diff).continuousAt.continuousWithinAt
  obtain ⟨z,hz,hg⟩:=intermediate_value_Icc hr hc ⟨hs.le,he⟩
  have hu:0<z:=hl.trans_lt (hz.1.lt_of_ne (fun e=>hs.ne (e.symm ▸ hg)))
  exact (hh _ hz).2 ((hh _ hz).1.cross ha hu hg)
theorem Chart.blank (h:Chart p a x D) (ht:T∈𝓝 x):
    ∃R∈𝓝 x,∀ᶠq:Base in 𝓝 (base p),Solo (fit p q) (a q)→(∀t∈T,¬Cross (fit p q) (a q) t)→
    ∀r∈R,0<r→D (r,q)<0:=by
  obtain ⟨U,hU,hj⟩:=zone (P:=fun r q=>Face p a D q r) h.see
  obtain ⟨a',b',hab,hk⟩:=mem_nhds_iff_exists_Ioo_subset.mp (inter_mem ht hU)
  obtain ⟨l,hl,hp,hh,hm⟩:=h.inner _ (Ioo_mem_nhds hab.1 hab.2)
  have hL:∀ᶠr in 𝓝 x,0<r→l≤r:=by
    rcases hh with hh|⟨rfl,_⟩
    · exact (eventually_gt_nhds hh).mono fun _ hr _=>hr.le
    exact Eventually.of_forall fun _ hr=>hr.le
  refine ⟨Ioo a' b'∩{r|0<r→l≤r},inter_mem (Ioo_mem_nhds hab.1 hab.2) hL,?_⟩
  filter_upwards [hj,hm] with q hj hm hw hT r hr hpos
  apply before hw hp (hr.2 hpos) (hm hw)
  intro z hz
  obtain ⟨hz,hv⟩:=hk (show z∈Ioo a' b' from ⟨hl.1.trans_le hz.1,hz.2.trans_lt hr.1.2⟩)
  exact ⟨hj _ hv,hT _ hz⟩
theorem Ride.stops (h:Ride p x k) (hc:Chart p a x D) (hv:Top v f b p (a (base p)) y)
    (hs:ContinuousAt a (base p)) (ht:T∈𝓝 x) (hk:col D (0,k) (loc p x)<0):h.Safe a (Empty p a T):=by
  obtain ⟨U,hU,hj⟩:=zone (P:=fun r q=>Face p a D q r) hc.see
  obtain ⟨R,hR,hr⟩:=hc.blank ht
  obtain ⟨B,hB,hk⟩:=h.reduce (hc.reg.of_le (by norm_num)) hk
  have hn:=near hv.toBand.toVessel hv.area hs hc.center (inter_mem hU (inter_mem hR hB))
  have h₀:Tendsto (fun w:Run=>w.1.2) (𝓝 (loc p x,0)) (𝓝 (base p)):=continuousAt_fst.snd
  filter_upwards [h₀.eventually hr,h₀.eventually hc.pre,h.limit.eventually hc.enter,hk,h.limit.eventually hj,h.limit.eventually hn]
    with w hr hp he hk hj hn hw ha hh
  refine ⟨he ?_,?_⟩
  · intro hz;exact (hk 0 (hz ▸ mem_of_mem_nhds hB) hh).trans (hp ha hz)
  intro t ht
  obtain ⟨hU,hR,hB⟩:=hn _ ht
  have hv: D (t,h.F w)<0:=(hk _ hB hh).trans (hr ha hw _ hR ht.hit.ray.pos)
  exact hv.ne ((hj _ hU).level ht.hit)
end Chambers.Skies.Median.Haven.Willow