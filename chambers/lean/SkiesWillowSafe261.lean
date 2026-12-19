import SkiesWillowSpeed261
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

theorem Ride.safe (h:Ride p x k) (hc:Chart p a x D) (hv:Top v f b p (a (base p)) y)
    (hs:ContinuousAt a (base p)) (he:h.Keeps D) (hk:Tuned p x D k):h.Safe a (Front p a):=by
  obtain ⟨U,hU,hj⟩:=zone (P:=fun r q=>Face p a D q r) hc.see
  obtain ⟨T,hT,hr⟩:=h.faster hk
  obtain ⟨l,u,hlu,hlt⟩:=mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hU hT)
  have hV:=Ioo_mem_nhds hlu.1 hlu.2
  have hn:=near hv.toBand.toVessel hv.area hs hc.center hV
  have h₀:Tendsto (fun w:Run=>w.1.2) (𝓝 (loc p x,0)) (𝓝 (base p)):=continuousAt_fst.snd
  filter_upwards [h₀.eventually hj,h₀.eventually hc.pre,h.limit.eventually hc.enter,he,hr,h.limit.eventually hj,h.limit.eventually hn,
    continuousAt_fst.fst.eventually hV] with w hi hp he hF hr hj hn hu hZ ha ht
  let q:=w.1.2
  let z:=h.F w
  let r:=w.1.1
  have hZ:Cross (fit p q) (a q) r:=hZ
  have hs:r∈Ioo l u:=hu
  have hf (s:ℝ)(hm:s∈Ioo l u):Face p a D q s∧Face p a D z s∧(0<s→col D rad (s,q)<col D rad (s,z)):=
    ⟨hi _ (hlt hm).1,hj _ (hlt hm).1,hr ht _ (hlt hm).2⟩
  have h₁:D (r,q)=0:=(hf r hs).1.level hZ
  have h₂:D (r,z)=0:=hF.trans h₁
  have hg (t s:ℝ) (ht:t∈Ioo l u) (hs:s∈Ioo l u) (hp:0≤t) (hh:t<s):
      D (t,z)-D (t,q)<D (s,z)-D (s,q):=lead hp hh fun x hx=>hf _ ⟨ht.1.trans_le hx.1,hx.2.trans_lt hs.2⟩
  refine ⟨he ?_,?_⟩
  · intro hx
    have hj:=hg 0 r (hx ▸ hlu) hs le_rfl hZ.ray.pos
    have hl:D (0,q)<0:=hp ha hx
    change D (0,z)<0
    linarith only [hj,hl,h₁,h₂]
  intro t hv
  have ht:=hn t hv
  obtain ⟨h₃,h₄⟩:=(hf _ ht).2.1.touch hv
  have hm (t s) (ht:t∈Ioo l u) (hs:s∈Ioo l u) (hp:0<t) (hh:t<s):0≤D (t,q)→0<D (s,q):=
    signs ha hp hh (fun x hx=>(hf _ ⟨ht.1.trans_le hx.1,hx.2.trans_lt hs.2⟩).1)
  rcases lt_trichotomy t r with hh|rfl|hh
  · have hj:=hg t r ht hs hv.hit.ray.pos.le hh
    have he:0≤D (t,q):=by linarith only [hj,h₁,h₂,h₃]
    exact (hm _ _ ht hs hv.hit.ray.pos hh he).ne' h₁
  · exact (((hf _ hs).1.sharp ha hZ).trans ((hf _ hs).2.2 hZ.ray.pos)).ne' h₄
  have hj:=hg r t hs ht hZ.ray.pos.le hh
  have he:=hm _ _ hs ht hZ.ray.pos hh h₁.ge
  linarith only [hj,h₁,h₂,h₃,he]
end Chambers.Skies.Median.Haven.Willow