import SkiesLarchVertical261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Larch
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

open Trine
variable {w:Data} {a:Price}
theorem Floor.excluded (h:Floor (Stray v) a v p y):False:=by
  obtain ⟨z,T,hT,hS,⟨w,hw,hn⟩,hf,hg⟩:=h.pick
  have hC:Chain v.lower (Dent.drop v z) T:=by
    refine ⟨hT,fun t _=>?_,hf⟩
    have hc:=v.lower_cont (p:=p) t
    refine ⟨hc.k,hc.q,hc.s,?_⟩
    exact ((Dent.drop_ct v).comp (f:=fun t:ℝ=>(z,t)) (continuous_const.prodMk continuous_id)).continuousAt
  obtain ⟨u,hu⟩:=(hf T ⟨hT.le,le_rfl⟩).act.install
  obtain ⟨r,hr,he⟩:=origin hu
  have hh:0<ell u:=pos_of_mul_neg_right (he.symm.trans_lt hg) (neg_nonpos.mpr hr.le)
  exact hn (hC.crosses (by rwa [v.back_lower,Dent.drop_zero]) (hS.outer hw) hu hh)
theorem sink (h:Coast.Outer (-1) w):Coast.Wave.Echo.Summit w:=by
  obtain ⟨v,p,hp,ht⟩:=opening h
  obtain ⟨a,y,hc⟩:=hp.afford
  by_contra! hn
  obtain ⟨u,t,hu⟩:=floor (show Stop (Stray v) a v p y from ⟨hc,hp,_,ht,hn⟩)
  exact hu.excluded
end Chambers.Skies.Median.Haven.Larch
namespace Chambers.Skies.Median
open Coast
theorem sunk {w:Trine.Data} (h:Backing 1 (-1) w):Coast.West w:=by
  rcases sink_docked h with hv|⟨z,hz,⟨u,hu,hj⟩,hg⟩
  · exact hv
  exact ⟨z,hz,(Haven.Larch.sink hu).prepend hj,hg⟩
theorem negative_sink:Bridges (Branch (-1) (-1)):=fun _ _ h g=>
  (sunk (as_backing h)).joins (sunk (as_backing g))
end Chambers.Skies.Median