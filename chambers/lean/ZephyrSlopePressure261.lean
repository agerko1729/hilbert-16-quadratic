import ZephyrSlopePort261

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
variable {g:ℝ→Params} {speed:ℝ→ℝ} {d:ℝ→Base}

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

theorem δ_pos (hp:Sun p) (hy:0<y):0<δ p y:=by have :=hp.left;unfold δ;positivity
theorem δ_le (hp:Sun p) (hy:0<y):δ p y≤1+2*p.q:=by
  have hh:0<1+2*p.q:=by linarith only [hp.left]
  rw [δ,div_le_iff₀ (by positivity)]
  linarith only [mul_pos hh hy,mul_nonneg hh.le (sq_nonneg y)]
theorem under (hp:Sun p) (hy:0<y) (he:y≤cut p):2*p.q≤δ p y:=by
  have hu:=hp.left
  rw [cut,le_div_iff₀ (by positivity)] at he
  rw [δ,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right he hy.le]
theorem beyond (hp:Sun p) (hx:0<x) (ht:cut p≤x) (hy:x≤y):δ p y≤δ p x:=by
  have hq:=hp.left
  have hh:=hx.trans_le hy
  have he:0≤(1+2*p.q)*(1+x)*(1+y)-(2+x+y):=by
    rw [cut,div_le_iff₀ (by positivity)] at ht
    linarith only [ht,mul_pos (show 0<2*p.q by positivity) hh,mul_pos (mul_pos (by positivity:0<1+2*p.q) hx) hh]
  unfold δ
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr hy) he]
namespace Port
variable (h:Port p V σ)
include h
local notation "A₀" => stop p σ
local notation "φ" => I p V σ (pole p)
theorem up (hy:0<y) (he:y<p.A):σ.1+δ p y<pressure p σ y:=by
  let x:=y/(p.A-y)
  have hh:=div_pos hy (sub_pos.mpr he)
  unfold pressure
  linarith only [sq_nonneg (y/(p.A-y)),mul_neg_of_neg_of_pos (show 2*p.q-1<0 by linarith only [h.small]) hh]
theorem pressure_bound (hy:0<y) (he:y≤A₀ ∨ p.A<y):σ.1+2*p.q≤pressure p σ y:=by
  rcases he with he|he
  · exact (add_le_add_right (under h.side hy (he.trans (min_le_right ..))) _).trans (h.up hy (he.trans_lt h.wide.2)).le
  let x:=y/(p.A-y)
  have hx:x< -1:=(div_lt_iff_of_neg (sub_neg.mpr he)).mpr (by linarith only [h.side.pos])
  change σ.1+2*p.q≤σ.1+δ p y-(2*p.q-1)*x+x^2
  linarith only [δ_pos h.side hy,mul_pos_of_neg_of_neg (show x+1<0 by linarith only [hx])
    (show x-2*p.q<0 by linarith only [hx,h.side.left])]
theorem strict (hy:0<y) (hh:y≤A₀∨p.A<y):0<pressure p σ y:=h.aim.trans_le (h.pressure_bound hy hh)
theorem back (hx:0<x) (hy:x≤y) (he:0≤σ.1+δ p y):0≤σ.1+δ p x:=by
  rcases le_total x (cut p) with ha|ha
  · linarith only [h.aim,under h.side hx ha]
  linarith only [he,beyond h.side hx ha hy]
end Port
end Zephyr.Slope
end Chambers.Ascend.Dune
