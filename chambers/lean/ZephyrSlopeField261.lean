import ZephyrSlopeCubic261
import ZephyrSlopeCord261
import ZephyrSlopeTest261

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
theorem dpoly {g₁ g₂:ℝ→ℝ} {u v:ℝ} (hx:HasDerivAt g₁ u t) (hy:HasDerivAt g₂ v t):
    HasDerivAt (fun t=>P p (g₁ t) (g₂ t)) (Pₓ p (g₁ t) (g₂ t)*u+Pᵧ p (g₁ t) (g₂ t)*v) t:=by
  have ha:=(((hx.fun_pow 2).const_mul (-p.k)).fun_mul hy).fun_add (hx.fun_mul (hy.fun_pow 2))
  have hb:=(ha.fun_add ((hy.fun_pow 3).const_mul p.C)).fun_add ((hx.const_mul (v₁ p)).fun_mul hy)
  have hc:=((hb.fun_add ((hy.fun_pow 2).const_mul (z₁ p))).fun_add (hx.const_mul (u₁ p))).fun_add (hy.const_mul (w₁ p))
  apply (hc.add_const (d₁ p)).congr_deriv
  unfold Pₓ Pᵧ;ring
def weighted (p:Params) (J:Maps) (β:Point) (t:ℝ):=J.weight p β t*P p (J.run β t).1 (J.run β t).2
theorem weightD (h:Joint.Regular J p D β) (hb:β.2=base p) (ht:t∈Icc 0 (J.time β)):
    HasDerivAt (weighted p J β) (J.weight p β t*LP p (J.run β t).1 (J.run β t).2) t:=by
  have hs:=h.solution ht
  have hw:=h.weightD ht
  rw [hb,original] at hs hw
  apply (hw.fun_mul (dpoly hs.fst hs.snd)).congr_deriv
  unfold LP;ring
def pad (y:ℝ):=y^2/(1+y)
def pad' (y:ℝ):=y*(2+y)/(1+y)^2
theorem padD (hy:0<y):HasDerivAt pad (pad' y) y:=by
  apply (((hasDerivAt_id' y).fun_pow 2).fun_div ((hasDerivAt_id' y).const_add 1) (by positivity)).congr_deriv
  unfold pad';ring
theorem pad_eq (hy:0<y):pad' y-(1+2*p.q)*pad y/y=δ p y-2*p.q∧p.h y*pad y=y*(y-p.A):=by
  unfold pad' pad δ Params.h;constructor <;> field_simp <;> ring
end Zephyr.Slope
end Chambers.Ascend.Dune
