import SkiesSycamoreSequence261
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

variable {b:ℝ}

namespace Sequence
variable (h:Sequence v f b p m y)
include h
def atN (n:ℕ):=fit p (h.data n).1
theorem fields:Tendsto (fun n=>code (h.atN n)) atTop (𝓝 (code p)):=
  tendsto_const_nhds.prodMk_nhds h.lands.fst_nhds
theorem models:Tendsto (fun n=>model (h.atN n)) atTop (𝓝 (model p)):=
  (fit_cont p).continuousAt.tendsto.comp h.lands.fst_nhds
theorem area:Area p:=Area.survives h.index h.lands.fst_nhds (fun n=>(h.valid n).a)
theorem zero:p.field.eval m=0:=by
  have hc:Continuous (fun z:Coeff×Plane=>vel z.1 z.2):=by unfold vel hom;fun_prop
  rw [evalu]
  refine tendsto_nhds_unique (hc.continuousAt.tendsto.comp (h.models.prodMk_nhds h.point)) ?_
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun n=>((evalu ..).symm.trans (h.valid n).zero).symm)
theorem pos:0<m.2:=lt_of_le_of_ne (ge_of_tendsto h.point.snd_nhds (Eventually.of_forall (fun n=>(h.valid n).pos.le))) (axis_zero h.area h.zero).1.symm
theorem trace:p.field.trace m≤0:=by
  rw [Ascend.trace]
  exact le_of_tendsto (Zeros.tr_continuous.continuousAt.tendsto.comp (h.models.prodMk_nhds h.point))
    (Eventually.of_forall (fun n=>(Ascend.trace ..).symm.trans_le (h.valid n).toTwin.sink.le))
theorem fixed:v.fit p:=(h.valid 0).fixed
theorem high:0<v.L p:=by
  have he:0≤v.L p:=ge_of_tendsto (v.L_cont.continuousAt.tendsto.comp h.fields) (Eventually.of_forall fun n=>(h.valid n).high.le)
  exact he.lt_of_ne (v.unbroken p h.fixed h.area).symm
theorem q:0<p.q:=(h.valid 0).q
theorem C:p.C<0:=(h.valid 0).C
theorem paid:Paid b p y:=by
  have hb:bill p y≤b:=le_of_tendsto ((pay_ct h.area).continuousAt.tendsto.comp h.lands)
    (Eventually.of_forall fun n=>(h.valid n).bill.2.1)
  have he:b<0:=(h.valid 0).bill.2.2
  have hy:y∈Icc (0:ℝ) 1:=isClosed_Icc.mem_of_tendsto h.lands.snd_nhds
    (Eventually.of_forall fun n=>Ioo_subset_Icc_self (h.valid n).bill.1)
  have ht:well p y<0:=(div_neg_iff.mp (hb.trans_lt he)).resolve_left (fun e=>(pow_pos (Vale.X_pos h.area) _).not_gt e.2) |>.1
  exact ⟨inner h.area h.q hy ht.le,hb,he⟩
theorem plot:Plot p m:=⟨h.area,h.q,h.C,h.zero,h.pos,y,Ioo_subset_Icc_self h.paid.1,value h.area h.paid⟩
theorem place (he:p.field.trace m=0) (hv:v.left<0):m=vertex p∧Bank p∧Proper v p:=by
  obtain ⟨hz,hm⟩:=h.area.at_vertex h.zero h.pos he
  have hk:Bank p:=⟨⟨h.plot.sun,hm.pole,h.area.theta.trans h.area.back,hm.positive⟩,Vale.X_pos h.area⟩
  have hh:=hk.quay h.plot.opens
  exact ⟨hz,hk,h.fixed,hh,h.high,fun r _=>v.center_high h.fixed hh hv ⟨r.left,r.right⟩⟩
end Sequence
end Chambers.Skies.Median.Haven.Sycamore