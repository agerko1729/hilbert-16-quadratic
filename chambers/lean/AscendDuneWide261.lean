import AscendDuneDepth261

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
include h
theorem wide (hu:0<Balance.u c) : ∀ᶠa in atTop,Wall (Sail.line c a) := by
  obtain ⟨hl,hr⟩:=ranges h hu
  have hq:=h.left
  have hk:=h.toSun.k_pos
  have hp:=ppos h
  let u:=value c*(c.k/2)^exponent c
  have hv:0<u:=by unfold u;positivity
  filter_upwards [eventually_gt_atTop (16:ℝ),eventually_gt_atTop (Balance.m₀ c),strip h,
    (tendsto_rpow_atTop (sub_pos.mpr hl)).eventually (eventually_gt_atTop (1/(u*c.q))),
    (tendsto_rpow_atTop (sub_pos.mpr hr)).eventually (eventually_gt_atTop (4*value c)),
    (tendsto_rpow_atTop hq).eventually (eventually_gt_atTop (16:ℝ))] with a ha hm hb hc hd he
  have hx:0<a:=by linarith only [ha]
  let p:=Sail.line c a
  have hh:=Sail.level h hx
  have hw:=amount_bound hh
  have ht:=wpos hh
  have hs:=bpos hh
  change W p*a^c.q≤B p at hw
  change u*a^exponent c≤B p ∧ B p≤value c*a^exponent c at hb
  change 16<a^c.q at he
  change 4*value c<a^(1+2*c.q-exponent c) at hd
  change 1/(u*c.q)<a^(exponent c-1) at hc
  change 0<W p at ht
  change 0<B p at hs
  refine ⟨ha,hm,?_,?_,?_⟩
  · change 16*W p≤B p;linarith only [mul_lt_mul_of_pos_left he ht,hw]
  · change 4*(W p)^2<a*B p
    have ho:0<a^c.q:=Real.rpow_pos_of_pos hx _
    rw [Real.rpow_sub hx,lt_div_iff₀ (Real.rpow_pos_of_pos hx _),Real.rpow_add hx,Real.rpow_one,
      show 2*c.q=c.q*(2:ℕ) by ring,Real.rpow_mul_natCast hx.le] at hd
    have hj:4*B p<a*(a^c.q)^2:=by linarith only [hd,hb.2]
    have hg:(W p*a^c.q)^2≤(B p)^2:=pow_le_pow_left₀ (mul_pos ht ho).le hw 2
    apply (mul_lt_mul_iff_left₀ (sq_pos_of_pos ho)).mp
    linarith only [hg,mul_lt_mul_of_pos_right hj hs]
  change a/c.q<B p
  rw [Real.rpow_sub hx,Real.rpow_one,div_lt_div_iff₀ (mul_pos hv hq) hx] at hc
  apply lt_of_lt_of_le _ hb.1
  apply (div_lt_iff₀ hq).mpr
  linarith only [hc]
end Breakwater
end Chambers.Ascend.Dune
