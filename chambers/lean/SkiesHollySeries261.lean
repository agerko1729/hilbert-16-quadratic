import SkiesHollyMax261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Holly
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

variable {a r u:ℝ}

variable {d:ℝ}

open Sycamore (Tile match_fit)

namespace Series
variable (h:Series v f b p m y)
include h

def atN (n:ℕ):=fit p (h.data n).1
theorem fields:Tendsto (fun n=>code (h.atN n)) atTop (𝓝 (code p)):=
  tendsto_const_nhds.prodMk_nhds h.lands.fst_nhds
theorem models:Tendsto (fun n=>model (h.atN n)) atTop (𝓝 (model p)):=
  (fit_cont p).continuousAt.tendsto.comp h.lands.fst_nhds
theorem area:Area p:=Area.survives h.index h.lands.fst_nhds (fun n=>(h.valid n).area)
theorem zero:p.field.eval m=0:=by
  have hc:Continuous (fun z:Coeff×Plane=>vel z.1 z.2):=by unfold vel hom;fun_prop
  rw [evalu]
  refine tendsto_nhds_unique (hc.continuousAt.tendsto.comp (h.models.prodMk_nhds h.point)) ?_
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun n=>((evalu ..).symm.trans (h.valid n).zero).symm)
theorem pos:0<m.2:=lt_of_le_of_ne (ge_of_tendsto h.point.snd_nhds (Eventually.of_forall (fun n=>(h.valid n).pos.le))) (axis_zero h.area h.zero).1.symm

theorem fixed:v.fit p:=(h.valid 0).go
theorem high:0<v.L p:=by
  have he:0≤v.L p:=ge_of_tendsto (v.L_cont.continuousAt.tendsto.comp h.fields) (Eventually.of_forall fun n=>(h.valid n).high.le)
  exact he.lt_of_ne (v.unbroken p h.fixed h.area).symm
theorem q:0<p.q:=(h.valid 0).span.q
theorem C:p.C<0:=(h.valid 0).span.C
theorem paid:Charge b p y:=by
  have hr:=((well_reg p).continuous.tendsto (base p,y)).comp h.lands
  change Tendsto (fun n=>well (h.atN n) (h.data n).2) atTop (𝓝 (well p y)) at hr
  have hb:well p y≤b:=le_of_tendsto hr
    (Eventually.of_forall fun n=>(h.valid n).paid.2.1)
  have he:b<0:=(h.valid 0).paid.2.2
  have hy:y∈Icc (0:ℝ) 1:=isClosed_Icc.mem_of_tendsto h.lands.snd_nhds
    (Eventually.of_forall fun n=>Ioo_subset_Icc_self (h.valid n).paid.1)
  have ht:well p y<0:=hb.trans_lt he
  exact ⟨Sycamore.inner h.area h.q hy ht.le,hb,he⟩
theorem plot:Plot p m:=⟨h.area,h.q,h.C,h.zero,h.pos,y,Ioo_subset_Icc_self h.paid.1,h.paid.2.1.trans_lt h.paid.2.2⟩

theorem band:Band v p m:=⟨⟨Span.build h.plot,h.zero,h.pos⟩,h.fixed,h.high,(h.valid 0).prior⟩
theorem edge:((base p,y),m)∈closure (Holly.valid v f b p):=
  isClosed_closure.mem_of_tendsto (h.lands.prodMk_nhds h.point) (Eventually.of_forall fun n=>(h.valid n).edge)
end Series
end Chambers.Skies.Median.Haven.Holly