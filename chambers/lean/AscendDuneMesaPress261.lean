import AscendDuneMesaLift261
import AscendDuneMesaBound261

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


namespace Mesa
open Bautin.Sky (g off railA res)
open Bautin.Sky.Flight (run)
open Arch.Arc
variable {p:Params} (u:Flight p) {a b t s:ℝ}
local notation "N" => Bautin.Sky.slope
local notation "δ₀"=>Bautin.Sky.dip

open FourCycles.Variation (κ)
open Course (Lift)
variable {b k:ℝ} {v:Base}
theorem upright (w:Range p) (hk:0<k) (hb:0≤b) (hz:0≤κ p):
    ∃l:Lift u,∃r>0,∀y,0<y→ r*(1+y)^2 ≤ k*y^2+l.act (kick p b k) y:=by
  obtain ⟨d,n,x,r,hd,hn,hx,hr,h⟩:=envelope u w
  refine ⟨lift u w.toSun b k hd hn hx,k*r,mul_pos hk hr,fun y hy=>?_⟩
  rw [act _ _ _ _ _ _ _ _ rfl hy]
  have ha:=south w.toSun
  have hq:=w.left
  have ho:=bench w
  have hv:0<bonus p y:=by unfold bonus;positivity
  linarith only [mul_le_mul_of_nonneg_left (h y hy) hk.le,mul_pos hk hv,mul_nonneg hb (base_act u w.toSun hz hy)]
structure Push (p:Params) (k : ℝ) (v:Base):Prop extends Range p where
  sink:k<0
  tilt:v.1=(kick p (-1) k).1
  shear:v.2.1-(kick p (-1) k).2.1< -k*off p/1000
  bias:v.2.2-(kick p (-1) k).2.2< -k*p.q*δ₀ p/1000
theorem straight (w:Range p) (hk:k<0):Push p k (kick p (-1) k):=by
  have ha:=south w.toSun
  have hq:=w.left
  have ho:=bench w
  have ht:=neg_pos.mpr hk
  exact ⟨w,hk,rfl,by rw [sub_self];positivity,by rw [sub_self];positivity⟩
theorem downward (w:Push p k v) (hz:0≤κ p):
    ∃l:Lift u,∃r>0,∀y,0<y→ k*y^2+l.act v y≤ -r*(1+y)^2:=by
  obtain ⟨d,n,x,r,hd,hn,hx,hr,h⟩:=envelope u w.toRange
  refine ⟨lift u w.toSun (-1) k hd hn hx,-k*r,mul_pos (neg_pos.mpr w.sink) hr,fun y hy=>?_⟩
  rw [act _ _ _ _ _ _ _ _ w.tilt hy]
  unfold bonus
  linarith only [mul_le_mul_of_nonpos_left (h _ hy) w.sink.le,base_act u w.toSun hz hy,
    mul_lt_mul_of_pos_right w.shear hy,w.bias]
theorem range₀ (h:Rest p) (hq:p.q<1/3) (ha:2<p.A):Range p:=⟨h.toSun,weak_power h,hq,ha⟩

end Mesa

end Chambers.Ascend.Dune
