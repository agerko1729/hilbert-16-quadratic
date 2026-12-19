import SkiesBirchBlaze261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Birch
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

open Chambers.Affine
variable {w:Trine.Data}
def seat (f:Coeff):Plane:=by
  classical
  exact if h:∃x,vel f x=0∧0≤det f x∧0<x.1 then h.choose else 0
theorem winner (h:w.Roots) {x:Plane} (hv:vel w.f x=0) (hd:0≤det w.f x) (hx:0<x.1):x=w.r:=by
  rcases h.marks hv hd with rfl|rfl|he
  · exact ((neg_neg_of_pos h.posA).not_gt hx).elim
  · exact ((neg_neg_of_pos h.hC).not_gt hx).elim
  exact he
theorem seat_eq (h:w.Roots):seat w.f=w.r:=by
  have hh:∃x,vel w.f x=0∧0≤det w.f x∧0<x.1:=⟨w.r,h.zn.2.2,h.marked.2.2.2.le,h.v⟩
  rw [seat,dite_eq_left hh]
  exact winner h hh.choose_spec.1 hh.choose_spec.2.1 hh.choose_spec.2.2
theorem seat_cont (h:w.Roots):ContinuousWithinAt seat {f|∃u:Trine.Data,u.Roots∧f=u.f} w.f:=by
  obtain ⟨b,hb⟩:=Zeros.branch_exists h.zn.2.2 h.marked.2.2.2.ne'
  have hp:0<(b w.f).1:=by rw [hb.start];exact h.v
  have hd:0<det w.f (b w.f):=by rw [hb.start];exact h.marked.2.2.2
  have hc:ContinuousAt (fun g=>det g (b g)) w.f:=Zeros.det_continuous.continuousAt.comp (f:=fun g=>(g,b g)) (x:=w.f) (continuousAt_id.prodMk hb.continuous)
  have hs:seat w.f=b w.f:=(seat_eq h).trans hb.start.symm
  refine hb.continuous.continuousWithinAt.congr_of_eventuallyEq ?_ hs
  filter_upwards [((hb.solves.and (hb.continuous.fst.eventually_const_lt hp)).and (hc.eventually_const_lt hd)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with f hf hx
  obtain ⟨u,hr,rfl⟩:=hx
  exact (seat_eq hr).trans (winner hr hf.1.1 hf.2.le hf.1.2).symm
def site (x:Coeff×Plane):TraceWall.S:=(x.1,x.2,seat x.1)
theorem site_eq (hw:w.Roots):site (w.f,w.q)=target w:=by simp [site,target,seat_eq hw]
theorem trace_path {S:Set ℝ} {F:ℝ→Coeff×Plane} {a b s:ℝ}
    (hab:JoinedIn S a b) (hc:ContinuousOn F S)
    (hg:∀t∈S,∃w:Trine.Data,w.Roots∧Lifted s w∧F t=(w.f,w.q)):
    JoinedIn (TraceWall.locus s 1) (site (F a)) (site (F b)):=by
  have hk:ContinuousOn (site∘F) S:=by
    intro t ht
    obtain ⟨w,hw,_,he⟩:=hg _ ht
    have hs:=seat_cont hw
    rw [←show (F t).1=w.f from congrArg Prod.fst he] at hs
    have hm:MapsTo (fun u=>(F u).1) S {f|∃u:Trine.Data,u.Roots∧f=u.f}:=by
      intro u hu
      obtain ⟨z,hz,_,he⟩:=hg _ hu
      exact ⟨z,hz,congrArg Prod.fst he⟩
    exact (hc t ht).fst.prodMk ((hc t ht).snd.prodMk (hs.comp (f:=fun u=>(F u).1) (x:=t) (hc t ht).fst hm))
  refine (hab.map hk).mono ?_
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨w,hw,hv,he⟩:=hg _ hu
  rwa [comp_apply,he,site_eq hw]
end Chambers.Skies.Median.Haven.Birch