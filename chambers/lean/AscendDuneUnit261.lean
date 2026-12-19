import AscendDunePivot261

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

namespace Balance
variable {t:Plane} {β:ℝ}
def base (b:Bool) : Set Plane := {t|0<t.1 ∧ t.1<1 ∧ 0<t.2 ∧ side b (1-3*t.1) ∧ side b (1-t.2)}
theorem convex : Convex ℝ (base b) := by
  intro x hx y hy a r ha hr he
  have ht {x y:ℝ} (s:ℝ) : 1-s*(a*x+r*y)=a*(1-s*x)+r*(1-s*y) := by linarith only [he]
  refine ⟨(convex_Ioi (0:ℝ)) hx.1 hy.1 ha hr he,(convex_Iio (1:ℝ)) hx.2.1 hy.2.1 ha hr he,
    (convex_Ioi (0:ℝ)) hx.2.2.1 hy.2.2.1 ha hr he,?_,?_⟩
  · change side b (1-3*(a*x.1+r*y.1))
    rw [ht]
    exact convex_sign hx.2.2.2.1 hy.2.2.2.1 ha hr he
  change side b (1-(a*x.2+r*y.2))
  rw [show 1-(a*x.2+r*y.2)=a*(1-x.2)+r*(1-y.2) by linarith only [he]]
  exact convex_sign hx.2.2.2.2 hy.2.2.2.2 ha hr he

def A (t:Plane) := t.2*((1-t.1)/t.1)
def C (t:Plane) := - (t.1*(1+t.1)/((1-t.1)*(1+2*t.1)^2))
def unit (t:Plane) (β:ℝ) : Shelf.Site :=
  ((t.1,C t),A t,(C t+(1+t.1)*(1+2*t.1)⁻¹^2)*(1-A t)-β,0)
def atP (t:Plane) (β:ℝ) := param (unit t β)
theorem sun (h:t∈base b) : Sun (atP t β) := by
  have hq:=h.1
  have hk:=sub_pos.mpr h.2.1
  have ha:=h.2.2.1
  refine ⟨(show 0<A t by unfold A;positivity),hq,h.2.1,neg_neg_of_pos (by positivity),?_⟩
  change 0<1+4*(1-t.1)*C t
  rw [show 1+4*(1-t.1)*C t=1/(1+2*t.1)^2 by unfold C;field_simp;ring]
  positivity
theorem angle (h:t∈base b) : (atP t β).θ=0 := by
  have hq:=h.1
  have hk:=sub_pos.mpr h.2.1
  dsimp [atP,unit,Shelf.form,Params.θ,Params.k,C];field_simp;ring
theorem pole (h:t∈base b) : (atP t β).α=0 := by
  unfold Params.α
  rw [height_eq (sun h).range,atP,Shelf.height_form]
  simp [unit]
theorem beta (h:t∈base b) : (atP t β).β=β := by
  have hs:=sun (β:=β) h
  have he:=(atP t β).interpolate_e hs.pos hs.range.2.2.2
  rw [pole h,sub_zero] at he
  change (C t+(1+t.1)*(1+2*t.1)⁻¹^2)*(1-A t)-β=
    (C t+(1+t.1)*(1+2*t.1)⁻¹^2)*(1-A t)-(atP t β).β at he
  linarith only [he]
theorem level (h:t∈base b) (hh:0<β) : Equal.Level (atP t β) :=
  ⟨sun h,pole h,angle h,(beta h).trans_gt hh⟩
theorem lean (h:t∈base b) : ((atP t β).A-m₀ (atP t β))*sign b<0 := by
  have hu:= (side_mul _).mp h.2.2.2.2
  have hv:=valid (sun (β:=β) h)
  have he:(atP t β).A=t.2*m₀ (atP t β):=rfl
  rw [he]
  linarith only [mul_pos hu hv]
theorem stable (h:t∈base b) : Stable (atP t β) b := by
  refine ⟨?_,(lean h).le⟩
  change side b (3*(1-t.1)-2)
  rw [show 3*(1-t.1)-2=1-3*t.1 by ring]
  exact h.2.2.2.1
end Balance
end Chambers.Ascend.Dune
