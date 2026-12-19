import ZephyrSlopeField261
import ZephyrSlopeValue261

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

open Joint (Maps)
variable {J:Maps} {D:Point→ℝ} {β:Point} {U:ℝ→ℝ}
def tune (p:Params) (σ:Plane):Plane:=((b₁ p+n₁ p*(σ.1+2*p.q))/d₂ p,c₁ p/d₂ p)
def forceDir (p:Params) (σ:Plane):=Braid.forceDir p (tune p σ)
def touch (p:Params) (U:ℝ→ℝ) (y:ℝ):=n₁ p/d₂ p*(pad y+U y)
def cost (p:Params) (σ:Plane) (U:ℝ→ℝ) (z:Plane):=
  (σ.1+δ p z.2+deriv U z.2 - (1+2*p.q)*U z.2/z.2)*(p.field.eval z).2 - force p z.2 (U z.2)
def potential (p:Params) (J:Maps) (β:Point) (σ:Plane) (U:ℝ→ℝ) (t:ℝ):=
  Braid.potential p J β (tune p σ) (touch p U) t + κ p/d₂ p*weighted p J β t
theorem touchD (hy:0<y) (hd:DifferentiableAt ℝ U y):HasDerivAt (touch p U) (n₁ p/d₂ p*(pad' y+deriv U y)) y:=
  ((padD hy).fun_add hd.hasDerivAt).const_mul _
theorem cancel (hp:Peak p) (hy:0<z.2) (hd:DifferentiableAt ℝ U z.2):
    d₂ p*Braid.cost p (tune p σ) (touch p U) z-LP p z.1 z.2=n₁ p*cost p σ U z:=by
  have hh:=hp.charge_pos
  have hn:n₁ p*(1+p.A)=d₂ p+f₁ p:=div_mul_cancel₀ _ (add_pos zero_lt_one hp.pos).ne'
  obtain ⟨h₁,h₂⟩:=pad_eq (p:=p) hy
  rw [degree hp.toSun,Braid.cost,(touchD hy hd).deriv]
  simp only [Braid.force,force,tune,touch,cost,Prod.mk.eta]
  field_simp at h₁ ⊢
  linear_combination n₁ p*(p.field.eval z).2*h₁ - z.2*n₁ p*h₂ + z.2^2*hn
theorem derivative (h:Joint.Regular J p D β) (w:Peak p) (hb:β.2=base p)
    (ht:t∈Icc 0 (J.time β)) (hu:DifferentiableAt ℝ U (J.run β t).2):
    HasDerivAt (potential p J β σ U) (J.weight p β t*(-(κ p*n₁ p/d₂ p))*cost p σ U (J.run β t)) t:=by
  have h₀:=h.upper t ht
  have hd:=Braid.derivative (σ:=tune p σ) h w.toSun hb ht (touchD (p:=p) h₀ hu).differentiableAt
  apply (hd.fun_add ((weightD h hb ht).const_mul (κ p/d₂ p))).congr_deriv
  have he:=cancel (σ:=σ) w h₀ hu
  have hh:=w.charge_pos
  field_simp
  linear_combination -J.weight p β t*κ p*he
end Zephyr.Slope
end Chambers.Ascend.Dune
