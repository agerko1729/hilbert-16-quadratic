import AscendDuneRock261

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

namespace Rock
theorem angled (h:Rest c) (ht:c.θ≤0) (hy:y≠0) (hr:0≤curve c y) :
    y*slope c y<c.R y := by
  have hq:=h.left
  have hk:=h.right
  have hv := (curve_eq h.range hy).symm ▸ hr
  have hh := nonneg_of_mul_nonneg_right hv (show 0<(1-c.q)*(1+2*c.q)^2*y^2 by positivity)
  have hθ := mul_nonpos_of_nonpos_of_nonneg ht (sq_nonneg y)
  linarith only [hh,hθ,h.corner ht]

theorem outfall (h:Rest c) (ht:c.θ≤0) (hy:c.A<y) (he:c.R y=0) : slope c y<0 := by
  have hp:=h.pos.trans hy
  rcases le_or_gt c.k (c.A*(1+c.q)) with hw|hw
  · have hu := angled h ht hp.ne' (curve_right h.pos h.left h.right hw hy.le)
    rw [he] at hu
    exact neg_of_mul_neg_right hu hp.le
  rw [(at_root h hp.ne' hy.ne' he).2]
  apply mul_neg_of_pos_of_neg (sub_pos.mpr hy)
  have hq:=h.left
  have ha:=h.pos
  have h₁ : (1+c.q)*c.A-c.k≤0 := by linarith only [hw]
  have h₂ : c.q*c.A-c.k≤0 := by linarith only [h₁,ha]
  have hu := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (sq_nonneg c.t)) h₁) h₂
  rw [←roof h] at hu
  have hr := (sub_nonpos.mp (nonpos_of_mul_nonpos_right hu (mul_pos h.toSun.k_pos (sq_pos_of_pos ha)))).trans ht
  have hk := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c.A) hr
  rw [factor h ha.ne'] at hk
  apply neg_of_mul_neg_right (a:=y^2) _ (sq_nonneg _)
  rw [factor h hp.ne']
  apply lt_of_lt_of_le _ hk
  refine add_lt_add_of_lt_of_le (mul_lt_mul_of_neg_left (by nlinarith only [ha,hy]) h.down) ?_
  gcongr

theorem inflow (h:Rest c) (ht:c.θ≤0) (hy:y< -1) (he:c.R y=0) : 0<slope c y := by
  have hp:y<0 := by linarith only [hy]
  rcases le_or_gt (c.A*c.k) (1+c.q) with hw|hw
  · have hu := angled h ht hp.ne (curve_left h.pos h.left h.right hw hy.le)
    rw [he] at hu
    exact pos_of_mul_neg_right hu hp.le
  have ha:=h.pos
  have hq:=h.left
  obtain ⟨hu,hv⟩ := at_root h hp.ne (hp.trans ha).ne he
  rw [hv]
  apply mul_pos_of_neg_of_neg (sub_neg.mpr (hp.trans ha))
  have hh:1+y<0 := by linarith only [hy]
  have hk:L c y<0 := neg_of_mul_pos_right ((sub_eq_zero.mp hu).trans_gt h.away) hh.le
  apply add_neg_of_neg_of_nonpos hk (mul_nonpos_of_nonpos_of_nonneg hh.le ?_)
  have h₁:2*c.q*c.A<(1+c.q)*(c.A-1) := by unfold Params.k at hw;linarith only [hw]
  have h₂ := mul_lt_mul_of_pos_left hy ((show 0<2*c.q*c.A by positivity).trans h₁)
  apply div_nonneg_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith only [h₁,h₂]))
  exact (show Odd 3 by norm_num).pow_nonpos hp.le

end Rock

end Chambers.Ascend.Dune
