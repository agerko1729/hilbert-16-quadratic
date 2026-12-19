import SkiesYewPressure261
import SkiesAshWell261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Sycamore
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.Variation (κ b₀)
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight)
open Ascend.Joint
open Ascend.Motion (col)
open Bautin.Sky.Press (V)
open ChamberWeakBound (X)
variable {m:Maps} {p:Params} {D:Point→ℝ} {u:Point} {x y d e:ℝ}

open FourCycles.Confinement (c₁ c₂)
open Birch (slide damping)
def velocity (p:Params) (y:ℝ):=4*p.C*y^3-3*p.e*y^2+2*(p.j-p.A*p.t)*y-c₁ p
def bend (p:Params) (y:ℝ):=damping p y+((V p).1+slide p y)/(p.A+y)+2*slide p y/y
set_option maxHeartbeats 1900000 in
theorem combine (h:Area p) (hy:0<y):
    Basin.speed p y (V p)+velocity p y*slide p y=bend p y*well p y+y^2*κ p*part p y:=by
  have hv:=hy.ne'
  have ha:=h.pos.ne'
  have ht:=h.bank.ne'
  have hA:=(add_pos zero_lt_one h.pos).ne'
  have hr:=(add_pos h.pos hy).ne'
  simp only [Basin.speed,velocity,bend,damping,slide,well,V,Params.direction,b₀,FourCycles.Variation.lam,κ,Basin.part,share]
  rw [p.R_expand ha]
  unfold c₁ c₂ Params.k Params.t
  generalize he : 1+2*p.q=z at ht ⊢
  field_simp
  rw [←he];ring
end Chambers.Skies.Median.Haven.Sycamore