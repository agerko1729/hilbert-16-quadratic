import SkiesWillowExclude261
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

theorem earlier (hc:Touch p m x) (hh:Below p m x) (ht:t∈Ioo 0 x):δ p.field m t<0:=by
  apply (hh _ ht).lt_of_ne
  intro he
  obtain ⟨R,hR,hS⟩:=Duets.longer hc.hit
  have hv:Cross p m t:=⟨hc.zero,hc.pos,hS _ ⟨ht.1,(ht.2.trans hR).le⟩,sub_eq_zero.mp he⟩
  have hm:IsLocalMax (δ p.field m) t:=by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact (hh _ hu).trans_eq he.symm
  exact (hc.guarded (hc.strong hh) hv ht.2.ne').2 hm.deriv_eq_zero
theorem strong_chart (hc:Touch p (a (base p)) x) (hh:Below p (a (base p)) x)
    (hs:AnalyticAt ℝ a (base p)):Chart p a x (gapD p a):=by
  let g:=hc.hit
  have ht:=hc.strong hh
  have ha:0<p.α:=((hc.region.mode g ht hc.slope.le).resolve_right (fun e=>hc.span.q.not_ge e.2.2.1.le)).2.2.1
  have hr:=regular_ray (fit_reg p).contDiffAt.analyticAt hs g.ray g.zero
  have hD:AnalyticAt ℝ (gapD p a) (loc p x):=hr.1
  refine ⟨hD.contDiffAt,strong_center hc ht,?_,?_,Eventually.of_forall (fun _ _ e=>(g.ray.pos.ne' e).elim),?_⟩
  · filter_upwards [hr.2,hD.eventually_analyticAt] with w hw hd
    exact ⟨hd.differentiableAt,fun _=>⟨hw,1,zero_lt_one,(one_mul _).symm,
      fun _=>(Ascend.radial hd.differentiableAt).trans (one_mul _).symm⟩⟩
  · have hp:Tendsto (fun q=>code (fit p q)) (𝓝 (base p)) (𝓝 (code p)):=tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [hp.eventually ((params_cont (v:=code p) hc.span.toIndex hc.span.pos).1.eventually_const_lt ha)] with w hw _
    exact hw
  intro T hT
  obtain ⟨l,hl,hx⟩:=((show ∀ᶠl in 𝓝[<] x,l∈T from nhdsWithin_le_nhds hT).and (Ioo_mem_nhdsLT g.ray.pos)).exists
  obtain ⟨R,hR,hS⟩:=Duets.longer g
  have hG:AnalyticAt ℝ (gapD p a) (loc p l):=(regular_ray (fit_reg p).contDiffAt.analyticAt hs (hS l ⟨hx.1,(hx.2.trans hR).le⟩) g.zero).1
  have hk:ContinuousAt (fun w:Base=>gapD p a (l,w)) (base p):=hG.continuousAt.comp (f:=fun w=>(l,w)) (continuousAt_const.prodMk continuousAt_id)
  exact ⟨l,hl,hx.1.le,Or.inl hx.2,(hk.eventually_lt_const (earlier hc hh hx)).mono (fun _ h _=>h)⟩
end Chambers.Skies.Median.Haven.Willow