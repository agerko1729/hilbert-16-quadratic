import AscendDunePitchStart261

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
namespace Arch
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

namespace Arc
open FourCycles Confinement Restoration One.Stable
open Load (Thread)
variable {b:Positive.Profile} {E:ℝ}

open FourCycles.Variation (κ)
open Motion (col Q)
open Joint (loc)

namespace Pitch
open Dune.Course (integral)
variable {L R σ:ℝ} {V:ℝ→ℝ}

namespace Port
variable (h:Port p V σ)
include h
local notation "A₀" => stop p σ
local notation "φ" => I p V σ (pole p)
local notation "χ" => I p V σ (ramp p σ)

theorem wide:0<A₀ ∧ A₀<p.A:=by
  have ha:=h.side.pos
  have hq:=h.side.left
  have hs:=h.aim
  unfold stop
  exact ⟨by positivity,(div_lt_iff₀ (by positivity)).mpr (mul_lt_mul_of_pos_left (by linarith) ha)⟩
theorem contrast {z:ℝ} (hy:0<y) (he:y≠p.A):force p y z=p.h y*(z-pole p y):=by
  have he:=sub_ne_zero.mpr he.symm
  unfold force pole Params.h
  field_simp;ring
theorem left_sign (hy:0<y) (ha:y<p.A):p.h y<0:=
  div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr ha) (by linarith)) hy
theorem right_sign (ha:p.A<y):0<p.h y:=by
  have hy:=h.side.pos.trans ha
  have hu:=sub_pos.mpr ha
  unfold Params.h;positivity
theorem angle (hy:0<y):force p y (ramp p σ y)=(1+y)*(2*p.q+σ)/(2*p.q)*(y-A₀):=by
  have hq:=h.side.left
  have hs:=h.aim
  unfold force ramp Params.h stop
  field_simp;ring
theorem pole_D (hy:0<y) (he:y≠p.A):HasDerivAt φ (pressure p σ y/W p V y) y:=by
  have he:=sub_ne_zero.mpr he.symm
  have hd:=((hasDerivAt_id' y).fun_pow 2).fun_div ((hasDerivAt_id' y).const_sub p.A) he
  apply (h.ID (f:=pole p) hy hd).congr_deriv
  have hv:=h.pos _ hy
  have hw:=h.Wp y
  simp only [residual,pressure,B,Params.h,pole]
  field_simp;ring
theorem ramp_D (hy:0<y):
    HasDerivAt χ ((1+y)*(2*p.q+σ)/(2*p.q*V y*W p V y)*(A₀-y)) y:=by
  have hd:HasDerivAt (ramp p σ) (σ/(2*p.q)) y:=((hasDerivAt_id' y).const_mul (σ/(2*p.q))).congr_deriv (mul_one _)
  apply (h.ID hy hd).congr_deriv
  have hq:=h.side.left
  have hs:=h.aim
  have hv:=h.pos _ hy
  have hw:=h.Wp y
  unfold residual B ramp stop Params.h
  field_simp;ring
theorem pressure_bound (hy:0<y) (hh:y≤A₀∨p.A<y):σ/(1+2*p.q)≤pressure p σ y:=by
  have hA:=h.side.pos
  have hs:=h.aim
  have hq:=h.side.left
  let x:=y/(p.A-y)
  change σ/(1+2*p.q)≤σ-(2*p.q-1)*x+x^2
  have hw:σ/(1+2*p.q)≤σ:=(div_le_self hs.le (by linarith))
  rcases hh with hh|hh
  · have ha:=sub_pos.mpr (hh.trans_lt h.wide.2)
    have hx:0<x:=div_pos hy ha
    have hm:2*p.q*x≤σ:=by
      rw [show 2*p.q*x=2*p.q*y/(p.A-y) by unfold x;ring,div_le_iff₀ ha]
      linarith only [(le_div_iff₀ (by positivity:0<2*p.q+σ)).mp hh]
    rcases le_total x (σ/(1+2*p.q)) with he|he
    · linarith only [(le_div_iff₀ (by positivity:0<1+2*p.q)).mp he,hx,sq_nonneg x,
        mul_le_mul_of_nonneg_left he (show 0≤2*p.q by positivity),div_mul_cancel₀ σ (by positivity:1+2*p.q≠0)]
    linarith only [hm,he,sq_nonneg x]
  have hx:x< -1:=(div_lt_iff_of_neg (sub_neg.mpr hh)).mpr (by linarith)
  nlinarith only [hw,hx,mul_neg_of_pos_of_neg hq (show x<0 by linarith)]
theorem strict (hy:0<y) (hh:y≤A₀∨p.A<y):0<pressure p σ y:=
  (div_pos h.aim (by linarith only [h.side.left])).trans_le (h.pressure_bound hy hh)
end Port
end Pitch
end Arc
end Arch

end Chambers.Ascend.Dune
