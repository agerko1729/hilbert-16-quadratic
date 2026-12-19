import ZephyrLakeKey261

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

namespace Lake
variable {u:ℝ}
namespace Pair
variable (h:Pair p u) (ha:∀y,0<F p u p.A y)
include h ha
theorem regular (hy:y≠0) (hv:p.R y=0):0< -y*slope p y:=by
  have hh:=h.force hy
  rw [hv,zero_mul] at hh
  have hi:=(mul_eq_zero.mp hh.symm).resolve_right (ha _).ne'
  have he:y=p.A∨y=root u:= (mul_eq_zero.mp hi).imp (fun e=>(sub_eq_zero.mp e).symm) sub_eq_zero.mp
  have hb:=h.slope_eq hy he
  have hn:=below h.unit
  rcases he with he|he
  · have hr:p.A+root u-2*y<0:=by linarith only [hn,h.sun.pos,he]
    have hs:slope p y<0:=neg_of_mul_neg_left (hb.trans_lt (mul_neg_of_neg_of_pos hr (ha _))) (sq_nonneg _)
    exact mul_pos_of_neg_of_neg (by linarith only [h.sun.pos,he]) hs
  have hr:0<p.A+root u-2*y:=by linarith only [hn,h.sun.pos,he]
  have hs:0<slope p y:=pos_of_mul_pos_left (hb.trans_gt (mul_pos hr (ha _))) (sq_nonneg _)
  exact mul_pos (by linarith only [hn,he]) hs
theorem good:Good p:=by
  have hn:=below h.unit
  refine ⟨h.sun,?_,?_,(p.xNull (root u),root u),hn,?_⟩
  · intro z hz
    obtain ⟨hy,_,hu,hv,_⟩:=station h.sun ((evalu ..).trans hz)
    rw [←determinant,hv]
    exact h.regular ha hy hu
  · have hv:=h.force (y:= -1) (by norm_num)
    have ht:0<p.A-(-1):=by linarith only [h.sun.pos]
    have he:=mul_pos (mul_pos ht (sub_pos.mpr (far h.unit))) (ha (-1))
    exact div_pos (pos_of_mul_pos_left (hv.trans_gt he) (sq_nonneg _)) (add_pos zero_lt_one h.sun.pos)
  rw [p.field_nullcline hn.ne,h.zeros (.inr rfl)];rfl
end Pair
def low (p:Params) (a:ℝ):=1/3<p.q ∨ (1+2*p.q)*(1+a)<5
def area (p:Params):Set Plane:={u|u.1∈Ioo 0 1 ∧ 0<u.2 ∧ low p u.2 ∧∀y,0<F p u.1 u.2 y}
def chart (p:Params) (v:Plane):=param (site p v)
theorem pair_chart (h:Sun p) (hv:m∈area p):Pair (chart p m) m.1:=by
  have ha:=(Arch.zeros (b:=rent p m.1 m.2) h hv.2.1)
  exact ⟨Arch.sun h hv.2.1,ha.1,hv.1,ha.2⟩
theorem air (h:Sun p) (ht:0<p.θ) (hv:m∈area p):Air (chart p m):=by
  have k:=pair_chart h hv
  exact ⟨k.good hv.2.2.2,ht,k.weak⟩
theorem slot (h:Good d) (he:d.α=0) (hq:d.q=p.q) (hc:d.C=p.C) (hl:low d d.A):codeP d∈site p '' area p:=by
  obtain ⟨u,k⟩:=pair h he
  have hf:F d=F p:=by funext u a y;unfold F Params.t;rw [hq,hc]
  have hp:rent d=rent p:=by funext u a;unfold rent Params.t;rw [hq,hc]
  have hs:Arch.chart d=Arch.chart p:=by funext a b;unfold Arch.chart Params.t;rw [hq,hc]
  refine ⟨(u,d.A),⟨k.unit,h.pos,?_,?_⟩,?_⟩
  · simpa only [low,←hq] using hl
  · rw [←hf];exact k.positive h.pure
  rw [site,←hs,←hp,←k.paid,Arch.origin (h.rest he)]
end Lake

end Zephyr
end Chambers.Ascend.Dune
