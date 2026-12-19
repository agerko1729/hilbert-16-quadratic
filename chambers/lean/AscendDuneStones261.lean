import AscendDuneMole261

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
theorem rock (hw:Wall c) : Good c:=by
  have hq:=h.left
  have hk:=h.toSun.k_pos
  have hd:=tpos h
  have ha:=h.pos
  have ht:1<c.A:=by linarith only [hw.1]
  have hv:c.t^2*(c.A/c.q)<c.β := by
    have he: c.A/c.q*c.t^2<c.k*c.β := (lt_div_iff₀ (sq_pos_of_pos hd)).mp hw.2.2.2.2
    have hh:c.k<1:=sub_lt_self _ hq
    linarith only [he,mul_lt_mul_of_pos_right hh h.away]
  apply h.good
  intro y hy he
  apply sub_neg.mpr
  have h₁:0≤1+y:=by linarith only [hy.1]
  rcases he.lt_or_gt with hx|hx
  · have h₂:(1+c.q)*(1-c.A)*y≤ -2*c.A*y := by
      have hz:=mul_le_mul_of_nonpos_right (show 1+c.q≤2 by linarith only [h.right]) (sub_nonpos.mpr ht.le)
      exact mul_le_mul_of_nonpos_right (by linarith only [hz]) hx.le
    have h₃:((1+c.q)*(1-c.A)*y-c.q*c.A)/y^2≤c.A/c.q:=by
      rw [div_le_div_iff₀ (sq_pos_of_ne_zero he) hq]
      linarith only [mul_le_mul_of_nonneg_right h₂ hq.le,mul_nonneg ha.le (sq_nonneg (y+c.q))]
    have h₄:Rock.L c y≤c.t^2*(c.A/c.q):=by
      rw [Rock.L,mul_div_assoc]
      exact (add_le_of_nonpos_left h.down.le).trans (mul_le_mul_of_nonneg_left h₃ (sq_nonneg _))
    apply lt_of_le_of_lt _ hv
    apply le_trans (mul_le_mul_of_nonneg_left h₄ h₁)
    exact mul_le_of_le_one_left (by positivity) (by linarith only [hx])
  have hu:Rock.L c y≤0:=by
    unfold Rock.L
    apply add_nonpos h.down.le
    have hd:=mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (add_pos zero_lt_one hq) (sub_neg.mpr ht)) hx
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
      (sub_nonpos.mpr (hd.le.trans (mul_pos hq ha).le))) (sq_nonneg _)
  exact (mul_nonpos_of_nonneg_of_nonpos h₁ hu).trans_lt h.away
end Breakwater
end Chambers.Ascend.Dune
