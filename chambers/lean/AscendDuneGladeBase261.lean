import AscendDuneGladeActive261
import AscendDuneGladeValues261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D


namespace Glade
open FourCycles Confinement Restoration One.Stable
open Duets (Cold)
open Gulf (Rail Desk)
variable {p:Params} {a b t s:ℝ}
local notation "idx" => FourCycles.One.index
open Dune.Stream (lo D₁ E₁)
local notation "Φ"=>Stream.P
open Stream.Rill (total)
variable {P:Positive.Profile}

namespace BasePoint
variable (h:BasePoint p m)
include h
theorem cold (hv:0<p.α):p.field.trace m<0:=by
  obtain ⟨_,_,hr,_,ht⟩:=station h.toSun h.base.1
  have ha:m.2<p.A:=h.base.2.2.1.lt_of_ne (fun he=>hv.ne' (h.pole (he ▸ hr)))
  rw [ht,Params.h]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr ha) (add_pos zero_lt_one h.base.2.1)) h.base.2.1
theorem desk (hv:0<p.α) (hb:Fence.Two.Below p) (hx:Cross p m x):Desk p m:=by
  obtain ⟨P,hP⟩:=h.shape
  have ht:=h.cold hv
  have hm:m∈p.field.marks:=⟨_,strong_orbit hx.periodic hx.zero (horiz p) ht.ne hx.surrounds⟩
  have hd:P.d<0:=hP.shift.lt_of_ne (by
    intro he
    have hu:=hP.repr.shift_eq;rw [he,mul_zero,zero_mul] at hu
    exact (mul_pos (add_pos zero_lt_one h.pos) hv).ne' hu)
  exact Gulf.desk (hP.upper hd hm hx.pos) hP hb ht.le
theorem joined (hv:p.α=0):m=vertex p∧Rest p:=by
  have ha:=h.weak hv
  have he:=station h.toSun h.base.1
  have ht:p.field.trace m=0:=by rw [he.2.2.2.2,Params.h,ha,sub_self,zero_mul,zero_div]
  have hm: m=vertex p:=(wide_vertex h.large h.base.1 h.base.2.1 ht).1
  exact ⟨hm,h.toSun,hv,h.beta,hm ▸ h.positive⟩
theorem stable (hv:p.α=0):FourCycles.One.Stable.Neutral p:=by
  obtain ⟨P,hP⟩:=h.shape
  have he:=(Fence.Two.levels hP.repr).1
  rw [(h.joined hv).2.flat,eq_comm,mul_eq_zero] at he
  exact ChamberInputs.joined_neutral hP.repr
    ((mul_eq_zero.mp (he.resolve_right (add_pos h.pos P.S_pos).ne')).resolve_left P.u_pos.ne')
theorem weak_good (hv:p.α=0) (hb:Fence.Two.Below p) (he:0≤lo p):Good p:=by
  let k:=(h.joined hv).2
  refine k.unbroken h.angle.le (fun _ hy hr=>?_ ) (fun _ hy hr=>hb _ ⟨hy,hr⟩)
  rw [Stream.force h.toSun hy.ne',hv,zero_mul,sub_zero]
  have hg:Φ p _<p.β:=(mul_neg_of_pos_of_neg (add_pos zero_lt_one hy)
    ((Stream.front h.toSun he hy).trans_lt h.angle)).trans h.beta
  exact mul_pos_of_neg_of_neg (sub_neg.mpr hr) (sub_neg.mpr hg)
end BasePoint
structure Edge (p:Params) (m:Plane) (x:ℝ):Prop extends Good p where
  angle:p.θ<0
  cold:p.field.trace m<0
  edge:Cross p m x
  climb:0≤deriv (Δ p m) x
theorem Edge.rail (w:Edge p m x):∃P,Rail p P:=Glade.rail w.toGood w.angle w.cold w.edge
theorem Edge.point (w:Edge p m x):BasePoint p m:=
  ⟨w.toSun,w.angle,reserve w.rail.choose_spec,ground w.rail.choose_spec w.toSun w.edge.zero w.edge.pos w.cold⟩
theorem edge (h:Rig 2 true p) (ht:p.θ<0):∃m x,Edge p m x:=by
  obtain ⟨m,z,w⟩:=h
  obtain ⟨a⟩:=w.toGlass.pair
  obtain ⟨_,hP⟩:=Gulf.start w (by decide) ht
  exact ⟨_,_,w.good,ht,w.signed,a.left,(rigid hP w.signed a).1.le⟩

end Glade

end Chambers.Ascend.Dune
