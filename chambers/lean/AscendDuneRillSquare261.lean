import AscendDuneRillSeed261
import AscendDuneRillReed261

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

namespace Stream.Rill
open FourCycles Confinement Restoration One.Stable
open Arch.Arc.Loom
variable {p:Params} {s t:ℝ} {v:Shelf.Site}

namespace Bank
def base:Set Plane:=Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1
def G (s:ℝ):=s*(1+s)/((1-s)*(1+2*s)^2)
def key (p:Params):Plane:=(p.q,-p.C/G p.q)
def select (a:Plane):Params:=⟨a.1,-a.2*G a.1,1,0,0⟩
def road (a:Plane):Shelf.Site:=site (select a) (center (select a))
theorem pos (hq:0<s) (hr:s<1):0<G s:=by have:=sub_pos.mpr hr;unfold G;positivity
theorem mem (h:Sun p) (ht:0<p.θ):key p∈base:=by
  have hg:=pos h.left h.right
  refine ⟨⟨h.left,h.right⟩,div_pos (neg_pos.mpr h.down) hg,(div_lt_one hg).mpr ?_⟩
  change 0<p.C+G p.q at ht;linarith only [ht]
theorem exactC (h:Sun p): (select (key p)).C=p.C:=by
  have hv:=pos h.left h.right
  change -(-p.C/G p.q)*G p.q=p.C
  field_simp
theorem road_key (h:Sun p):road (key p)=site p (center p):=by
  unfold road site Arch.chart depth Params.θ
  rw [exactC h];rfl
theorem valid {a:Plane} (ha:a∈base):Sun (select a)∧0<(select a).θ:=by
  have hq:=ha.1.1
  have hk:=sub_pos.mpr ha.1.2
  have hv:=pos hq ha.1.2
  have ht:=mul_lt_mul_of_pos_right ha.2.2 hv
  have hn:0<(select a).θ:=by change 0< -a.2*G a.1+G a.1;linarith only [ht]
  refine ⟨⟨zero_lt_one,hq,ha.1.2,mul_neg_of_neg_of_pos (neg_neg_of_pos ha.2.1) hv,?_⟩,hn⟩
  change 0<1+4*(1-a.1)*(-a.2*G a.1)
  have he:1-4*(1-a.1)*G a.1=1/(1+2*a.1)^2:=by unfold G;field_simp;ring
  linarith only [he,mul_lt_mul_of_pos_left ht hk,show 0<1/(1+2*a.1)^2 by positivity]
theorem steady:ContinuousOn road base:=by
  intro a ha
  apply ContinuousAt.continuousWithinAt
  have hq:=ha.1.1
  have hk:=sub_pos.mpr ha.1.2
  have hb:0<1-a.1-a.1*((1-a.1)/(1+a.1)):=(between (valid ha).1).front
  unfold road site Arch.chart depth center select Params.t Params.θ Params.k G
  fun_prop (disch:=positivity)
theorem joined:IsPreconnected (road '' base):= (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ steady
end Bank

end Stream.Rill
end Chambers.Ascend.Dune
