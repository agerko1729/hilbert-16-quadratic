import AscendDuneCourse261
import AscendDuneFormula261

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
open Duets (Limits Free Stem)
variable {R : ℝ}

namespace Stream
def lo (c:Params) := (1+c.q)*c.A-c.k
def hi (c:Params) := (1+c.q)-c.k*c.A
theorem roof (h:Sun c) : D₁ c+2*E₁ c=c.t^2*hi c :=by
  unfold D₁ E₁ hi Params.k;ring
theorem ceiling (h:Sun c) (he:0≤hi c) : E₁ c≤c.θ-c.C:=by
  apply (mul_le_mul_iff_right₀ h.k_pos).mp
  rw [angle h]
  unfold E₁ hi at *
  linarith only [mul_nonneg (mul_nonneg (sq_nonneg c.t) h.left.le) he]
theorem tail (h:Sun c) (hx:1<x) (hd:0≤Rock.K c (-x)) (hp:0<P c (-x)) : P c (-x)≤c.θ := by
  have hpos:=zero_lt_one.trans hx
  have he:=E_pos h
  have han := neg_ne_zero.mpr hpos.ne'
  have hs:x^3*(P c (-x)+(x-1)*Rock.K c (-x))=(x-1)^2*(D₁ c*x+2*E₁ c):=by
    rw [expand han,expand' han];field_simp;ring
  have hg:x^3*Rock.K c (-x)=c.C*x^3+(E₁ c-D₁ c)*x-2*E₁ c:=by
    rw [expand' han];field_simp;ring
  have hb:0<D₁ c*x+2*E₁ c:=pos_of_mul_pos_right (hs ▸ (show 0<x^3*(P c (-x)+(x-1)*Rock.K c (-x)) by positivity)) (sq_nonneg _)
  have hr:0<hi c:=by
    have hw:0<D₁ c+2*E₁ c:=pos_of_mul_pos_left (b:=x)
      (by linarith only [hb,mul_pos he (sub_pos.mpr hx)]) hpos.le
    rw [roof h] at hw
    exact pos_of_mul_pos_right hw (sq_nonneg _)
  have hn:D₁ c≤E₁ c:=by
    have hu:0≤(E₁ c-D₁ c)*x:=by
      linarith only [mul_nonneg (pow_nonneg hpos.le 3) hd,hg,he,mul_neg_of_neg_of_pos h.down (pow_pos hpos 3)]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hu hpos)
  have hh:0≤D₁ c+2*E₁ c:=by rw [roof h];positivity
  apply (mul_le_mul_iff_right₀ (pow_pos hpos 3)).mp
  linarith only [hs,hg,mul_nonneg (sub_nonneg.mpr hn) (show 0≤(x-1)^2*x by positivity),
    mul_nonneg (show 0≤x^4 by positivity) hd,mul_nonneg hh hpos.le,
    mul_le_mul_of_nonneg_left (ceiling h hr.le) (show 0≤x^3 by positivity)]
theorem Course.inflow (h:Course c) (hy:y< -1) (he:c.R y=0) : 0<slope c y:=by
  have hv:y<0:=by linarith
  have hp:0<c.A-y:=by linarith only [h.pos,hv]
  rw [force h.toSun hv.ne] at he
  have hb:c.α+c.β≤P c y := by
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [he,mul_nonpos_of_nonpos_of_nonneg h.trace (add_pos zero_lt_one h.pos).le]
  have hh:c.θ<P c y:=by linarith only [h.margin,mul_nonneg h.turn h.pos.le,hb]
  rw [rise h.toSun hv.ne]
  by_contra! hd
  have hk:0≤Rock.K c y:=nonneg_of_mul_nonneg_right (a:=c.A-y) (by linarith only [hd,hb]) hp
  have hr:=tail h.toSun (x:= -y) (by linarith) (by rwa [neg_neg]) (by rw [neg_neg];exact h.turn.trans_lt hh)
  rw [neg_neg] at hr
  exact hh.not_ge hr
end Stream

end Chambers.Ascend.Dune
