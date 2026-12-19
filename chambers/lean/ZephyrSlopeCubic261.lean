import AscendDuneBraidActive261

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
namespace Zephyr.Slope
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

open FourCycles (Params)
open Channel (Drag Hitch)
open Bautin.Sky (Mismatch)
variable {v:Shelf.Site}

open FourCycles.One (largeRadius index)
variable {a b:ℝ}

open Dune.Course (Lift Track pace power coeff transport)
variable {speed:ℝ→ℝ} {d:ℝ→Base}

open Shelf (room)
local notation "idx"=>FourCycles.One.index
variable {k T : ℝ}
open FourCycles Confinement Restoration One.Stable
open Load (Thread)
open Arch.Arc
open Motion (col Q)
open Joint (loc)
open Dune.Course (integral)
variable {L R:ℝ} {σ:Plane} {V:ℝ→ℝ}

def dry (p:Params):=p.k*p.A-1-p.q
def v₁ (p:Params):=p.k*(p.A-1)/p.q
def u₁ (p:Params):= -p.k*Bautin.Sky.dip p
def z₁ (p:Params):=p.e+p.C*(p.A-1)/p.q
def d₁ (p:Params):=g p*v₁ p*p.t
def w₁ (p:Params):=p.t*(-2*p.k*p.j+2*g p+p.j*p.k/(1+p.q)-(p.A-1)*v₁ p*p.t)
def b₁ (p:Params):=2*g p-2*p.k*p.j-2*p.q*w₁ p
def c₁ (p:Params):= -2*p.k*p.e+(1-2*p.q)*z₁ p
def d₂ (p:Params):= -(p.j+3*g p*p.C+v₁ p*p.e+(p.A-1)*z₁ p+p.C*u₁ p-w₁ p)
def f₁ (p:Params):=p.j*v₁ p+2*g p*z₁ p+u₁ p*p.e+(p.A-1)*w₁ p-d₁ p-g p*c₁ p
def n₁ (p:Params):=(d₂ p+f₁ p)/(1+p.A)
def P (p:Params) (x y:ℝ):= -p.k*x^2*y+x*y^2+p.C*y^3+v₁ p*x*y+z₁ p*y^2+u₁ p*x+w₁ p*y+d₁ p
def Pₓ (p:Params) (x y:ℝ):= -2*p.k*x*y+y^2+v₁ p*y+u₁ p
def Pᵧ (p:Params) (x y:ℝ):= -p.k*x^2+2*x*y+3*p.C*y^2+v₁ p*x+2*z₁ p*y+w₁ p
def LP (p:Params) (x y:ℝ):=Pₓ p x y*(p.field.eval (x,y)).1+Pᵧ p x y*(p.field.eval (x,y)).2-p.field.trace (x,y)*P p x y
theorem degree (h:Sun p) (x y:ℝ):LP p x y=(b₁ p+c₁ p*y)*(p.field.eval (x,y)).2-d₂ p*y^2+f₁ p*y:=by
  have hh:=h.left
  have h₁:-p.k*g p=(1+p.q)*u₁ p:=by unfold u₁ Bautin.Sky.dip;field_simp
  have h₂:p.k*(p.A-1)=p.q*v₁ p:=by unfold v₁;field_simp
  have h₃:g p*v₁ p=(1+2*p.q)*d₁ p:=by unfold d₁ Params.t;field_simp
  have h₄:p.e+p.C*(p.A-1+v₁ p)=z₁ p:=by unfold v₁ z₁ Params.k;field_simp;ring
  have h₅:p.j*u₁ p+(p.A-1)*d₁ p+g p*w₁ p=b₁ p*g p:=by
    unfold b₁ w₁ d₁ u₁ Bautin.Sky.dip Params.t;field_simp;ring
  simp only [LP,P,Pₓ,Pᵧ,b₁,c₁,f₁,d₂,Params.k,Params.field,FourCycles.Field.eval,FourCycles.Field.trace,Bautin.Sky.g] at *
  simp only [Params.t,Poly.eval,Poly.dx,Poly.dy] at *
  linear_combination x^2*h₁ + x^2*y*h₂ + x*h₃ + y^3*h₄ + h₅
end Zephyr.Slope
end Chambers.Ascend.Dune
