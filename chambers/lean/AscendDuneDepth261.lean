import AscendDuneStones261
import AscendDuneCruise261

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

namespace Breakwater
open Equal (Level)
open Bautin.Sky (res)
variable (h:Level c) (v:Flight c) {a r s t:ℝ}
def value (c:Params):= B c/Shelf.scale c c.A
def exponent (c:Params) := 1/c.k
include h
theorem ppos:0<value c:=div_pos (bpos h) (Shelf.scale_pos ..)
theorem ranges (hu:0<Balance.u c) : 1<exponent c ∧ exponent c<1+2*c.q:=by
  have hk:=h.toSun.k_pos
  have hh:c.k<1:=sub_lt_self _ h.left
  constructor
  · exact (lt_div_iff₀ hk).mpr (by linarith only [hh])
  apply (div_lt_iff₀ hk).mpr
  unfold Balance.u Params.k at hu
  unfold Params.k
  linarith only [mul_pos h.left (show 0<1-2*c.q by linarith only [hu])]
theorem amount (ha:0<a):B (Sail.line c a)=value c*Shelf.scale c a:=by
  rw [value,B,(Sail.zeros h.toSun ha).2]
  change c.k*((c.β/Shelf.scale c c.A)*Shelf.scale c a)/c.t^2=B c/Shelf.scale c c.A*Shelf.scale c a
  unfold B;ring
theorem strip : ∀ᶠa in atTop,
    value c*(c.k/2)^exponent c * a^exponent c ≤ B (Sail.line c a) ∧
    B (Sail.line c a)≤value c * a^exponent c:=by
  have hk:=h.toSun.k_pos
  have hq:=h.left
  have hh:c.k<1:=sub_lt_self _ hq
  have hx:0<exponent c:=one_div_pos.mpr hk
  have hv:=ppos h
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_gt_atTop (2*(1+c.q)/c.k)] with a ha hs
  have hy:c.k/2*a≤ -Shelf.room c a:=by unfold Shelf.room;linarith only [(div_lt_iff₀ hk).mp hs]
  have hz: -Shelf.room c a≤a:=by unfold Shelf.room;linarith only [mul_lt_mul_of_pos_right hh ha,hq]
  have hm:0< -Shelf.room c a:=(show 0<c.k/2*a by positivity).trans_le hy
  have he:Shelf.scale c a=(-Shelf.room c a)^exponent c:=by
    rw [Real.rpow_def_of_pos hm,Real.log_neg_eq_log]
    unfold Shelf.scale exponent;ring_nf
  rw [amount h ha,he,mul_assoc,←Real.mul_rpow (by positivity) ha.le]
  constructor <;> gcongr
theorem amount_bound : W c * c.A^c.q ≤ B c:=by
  have ha:=h.pos
  have hq:=h.left
  have hb:=bpos h
  have hj:FourCycles.Saddle.J c c.A * c.A^c.q = c.A/(1+c.A) := by
    rw [FourCycles.Saddle.J,FourCycles.Saddle.S,div_mul_eq_mul_div,←Real.rpow_add ha,
      show c.k+c.q=1 by unfold Params.k;ring,Real.rpow_one]
  rw [W,div_mul_eq_mul_div,mul_assoc,hj,div_le_iff₀ (add_pos zero_lt_one hq)]
  apply mul_le_mul_of_nonneg_left _ hb.le
  exact (div_le_one_of_le₀ (le_add_of_nonneg_left zero_le_one) (by positivity)).trans (le_add_of_nonneg_right hq.le)
end Breakwater
end Chambers.Ascend.Dune
