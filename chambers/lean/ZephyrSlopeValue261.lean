import ZephyrSlopeCubic261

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

def gain (p:Params):=p.β*dry p/(p.q*(1+p.q))
def debt (p:Params):=p.α*((1+p.q)*p.A-p.k)/(p.q*(1+p.q))
def cost₀ (p:Params):=p.α+p.β+(p.A-1)*p.k*p.θ/p.q
theorem cost_eq (h:Sun p):c₁ p=cost₀ p:=by
  have hh:=h.left
  have hk:=h.k_pos
  unfold c₁ z₁ cost₀
  rw [p.interpolate_e h.pos h.range.2.2.2]
  unfold Params.θ Params.t
  field_simp;unfold Params.k;ring
theorem charge_eq (h:Sun p):d₂ p=gain p+debt p:=by
  have hh:=h.left
  unfold d₂ gain debt dry w₁ z₁ v₁ u₁ Bautin.Sky.dip Bautin.Sky.g
  rw [p.interpolate_j h.pos h.range.2.2.2,p.interpolate_e h.pos h.range.2.2.2]
  unfold Params.t Params.k
  field_simp;ring
theorem gain_eq (h:Sun p):n₁ p=gain p:=by
  have hh:=h.left
  have ha:=h.pos
  rw [n₁,charge_eq h]
  unfold f₁ c₁ d₁ gain debt dry w₁ z₁ v₁ u₁ Bautin.Sky.dip Bautin.Sky.g
  rw [p.interpolate_j h.pos h.range.2.2.2,p.interpolate_e h.pos h.range.2.2.2]
  unfold Params.t Params.k
  field_simp;ring
structure Peak (p:Params):Prop extends Sun p where
  inner:0<p.α
  outer:0<p.β
  angle:0<p.θ
  short:p.q<1/2
  tall:0<dry p
namespace Peak
variable (h:Peak p)
include h
theorem over_one:1<p.A:=by have he:=h.tall;unfold dry Params.k at he;linarith only [he,h.left,mul_pos h.left h.pos]
theorem gain_pos:0<n₁ p:=by
  rw [gain_eq h.toSun,gain]
  have :=h.left;have :=h.outer;have :=h.tall;positivity
theorem debt_pos:0<debt p:=by
  have :=h.left;have :=h.inner
  have he:0<(1+p.q)*p.A-p.k:=by unfold Params.k;linarith only [h.over_one,h.left,mul_pos h.left h.pos]
  unfold debt;positivity
theorem charge_pos:0<d₂ p:=by rw [charge_eq h.toSun,←gain_eq h.toSun];exact add_pos h.gain_pos h.debt_pos
theorem cost_pos:0<c₁ p:=by
  rw [cost_eq h.toSun,cost₀]
  have :=h.inner;have :=h.outer;have :=h.angle;have :=h.left;have :=h.k_pos;have :=sub_pos.mpr h.over_one;positivity
theorem scale_pos:0<κ p:=by
  apply div_pos _ h.pos
  exact (div_pos_iff_of_pos_right (add_pos zero_lt_one h.pos)).mp h.inner
end Peak
end Zephyr.Slope
end Chambers.Ascend.Dune
