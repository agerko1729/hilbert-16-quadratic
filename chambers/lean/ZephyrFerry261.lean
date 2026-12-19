import ZephyrShearPath261
import ZephyrShearCalm261
import ZephyrShearMark261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {q0 : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c : Params} {z : Plane} {b : Bool}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
variable {v : Shelf.Site}
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
open Duets (regular_cross)
open FourCycles.Restoration FourCycles.One.Stable
local notation "Δ" => Duets.D
open Fence.Port (Pair)
variable {x y : ℝ}

open Bautin.Sky (Tent res off g)
local notation "δ₀" => Bautin.Sky.dip
namespace Zephyr
variable {p d:Params} {s w:ℝ}

namespace Shear
variable (h:Shear p d s w)
include h
theorem rear_cold (hz:p.field.trace z<0) (hl:z.2<0):d.field.trace (h.shrink z)<0:=by
  apply neg_of_mul_neg_right _ h.pos.le
  rw [h.trace_eq]
  exact add_neg_of_neg_of_nonpos hz (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.tilt) hl.le)
theorem good (hp:Good p):Good d:=by
  obtain ⟨z,hz,he⟩:=hp.rear
  let a:=h.shrink z
  have hl:a.2<0:=div_neg_of_neg_of_pos hz h.width
  have hv:d.field.trace a<0:=h.rear_cold (hp.back he hz) hz
  have hh:d.field.eval a=0:=h.mark he
  have hb:=h.day
  have hf:=h.pure hp.pure
  refine ⟨hb,hf,?_,a,hl,hh⟩
  obtain ⟨_,_,hm,_,ht⟩:=station hb hh
  rw [ht,Params.h,show (a.2-d.A)*(1+a.2)/a.2=(a.2-d.A)/a.2*(1+a.2) by ring] at hv
  have hu:=div_pos_of_neg_of_neg (sub_neg.mpr (hl.trans hb.pos)) hl
  have he:a.2< -1:=by linarith only [neg_of_mul_neg_right hv hu.le]
  exact div_pos (Dune.rise hf (by norm_num) he hm.ge) (add_pos zero_lt_one hb.pos)
end Shear

structure Move (p:Params) (m z:Plane) (T:ℝ):Prop extends Backing 1 true p m z where
  angle:0<p.θ
  endpos:0<T
  reach:inc p T= -p.field.trace m/m.2
theorem launch_move (h:Backing 1 true p m z) (ha:0<p.θ):∃T,Move p m z T:=by
  obtain ⟨T,ht,he⟩:=reaches h.toSun (div_pos (neg_pos.mpr h.signed) h.up)
  exact ⟨T,h,ha,ht,he⟩

namespace Move
variable {T t:ℝ} (h:Move p m z T)
include h
def first (_:Move p m z T) (t:ℝ):Plane:=(m.1/(1+t),m.2/base p t)
theorem trace_first (ht:0≤t):
    (1+t)*(path p t).field.trace (h.first t)=(inc p t-inc p T)*m.2:=by
  have he:=(sheared h.toSun ht).trace_eq m
  rw [amplify h.toSun ht] at he
  rw [sub_mul,h.reach,div_mul_cancel₀ _ h.up.ne']
  change _*(path p t).field.trace (h.first t)=_ at he
  linarith only [he]
theorem sink (ht:t∈Ico 0 T):(path p t).field.trace (h.first t)<0:=by
  apply neg_of_mul_neg_right _ (sheared h.toSun ht.1).pos.le
  rw [h.trace_first ht.1]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr (climb h.toSun ht.1 ht.2)) h.up
theorem weak:(path p T).field.trace (h.first T)=0:=by
  have he:=h.trace_first h.endpos.le
  rw [sub_self,zero_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (sheared h.toSun h.endpos.le).pos.ne'
end Move

end Zephyr
end Chambers.Ascend.Dune
