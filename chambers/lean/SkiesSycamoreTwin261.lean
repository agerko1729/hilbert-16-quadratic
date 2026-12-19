import SkiesSycamorePlot261
import AscendDuetExtract261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Sycamore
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

open FourCycles.Confinement FourCycles.Restoration
open Fence.Port (Pair)
theorem banked (hx:Cross p m x) (ht:p.field.trace m<0) (hd:deriv (δ p.field m) x<0):
    ∃ I J,Banked p m I J:=by
  obtain ⟨_,R,_,_,hr,_,_,hv⟩:=sink_window hx ht hx.ray.pos le_rfl
  obtain ⟨hu,hl⟩:=falls hd (sub_eq_zero.mpr hx.fix)
  obtain ⟨J,hJ,hj⟩:=(hu.and (Ioo_mem_nhdsGT hr)).exists
  obtain ⟨I,hI,hi⟩:=(hl.and (Ioo_mem_nhdsLT hx.ray.pos)).exists
  exact ⟨I,J,⟨hx.ray.pos.trans hj.1,fun y hy=>hv y ⟨hy.1,hy.2.trans hj.2.le⟩,hJ⟩,hi.1,hi.2.trans hj.1,hI,ht⟩
structure Twin (p:Params) (m:Plane):Prop extends Plot p m where
  placed:(model p,m)∈Ash.Side 2
namespace Twin
variable (h:Twin p m)
include h
theorem live:model p∈U:=h.placed.2.1
theorem sink:p.field.trace m<0:=by rw [trace];simpa using h.placed.1.2
theorem sizes:(p.field.nest m).encard=2:=by
  rw [←model_field];exact congrArg Prod.snd h.placed.2.2
theorem pair:Nonempty (Pair p m):=Fence.Port.pair h.zero h.pos h.sizes.ge
theorem down:∃x,Cross p m x∧deriv (δ p.field m) x<0:=by
  obtain ⟨t⟩:=h.pair
  obtain ⟨r,hr,hd⟩:=Duets.downward t
  exact ⟨r,hr,lt_of_le_of_ne hd (Duets.regular_cross h.live hr)⟩
theorem no_later (hx:Cross p m x) (hd:deriv (δ p.field m) x<0) (hy:Cross p m y):y≤x:=by
  obtain ⟨t,ht,hT,he⟩:=Dune.sink_up hx h.sink
  have hu:t<x:=ht.lt_of_ne (fun e=>hd.not_ge (e ▸ he))
  let s:Pair p m:=⟨t,x,hT,hx,hu⟩
  have hh:y∈hits p.field m:=⟨hy.ray,sub_eq_zero.mpr hy.fix⟩
  rw [Duets.exhaust s h.sink.ne h.sizes.le,mem_insert_iff,mem_singleton_iff] at hh
  exact hh.elim (fun e=>e.trans_le hu.le) (fun e=>e.le)
theorem descends:Descends p m:=by
  obtain ⟨x,hx,hd⟩:=h.down
  refine ⟨x,hx,fun y hy hv=>?_⟩
  rw [le_antisymm (h.no_later hx hd hv) hy];exact hd
theorem before (hx:Cross p m x) (hd:deriv (δ p.field m) x<0) (hy:∀t∈Icc x y,HasRay p.field m t)
    (he:0<δ p.field m y):y≤x:=by
  by_contra! hh
  obtain ⟨r,hr,hg,hk⟩:=find_cross true (f:=δ p.field m) hh
    (fun r hr=>((hy r hr).regular hx.zero).1.sub analyticAt_id) ⟨(sub_eq_zero.mpr hx.fix).le,he.le⟩
  rw [le_antisymm (h.no_later hx hd ⟨hx.zero,hx.pos,hy _ hr,sub_eq_zero.mp hg⟩) hr.1] at hk
  exact hd.not_ge hk
end Twin
end Chambers.Skies.Median.Haven.Sycamore