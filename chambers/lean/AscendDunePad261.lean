import AscendDuneBorder261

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

namespace Equal
theorem central (h:Level c) (hv:Balance.u c≤0) (he:c.A=Balance.m₀ c) : Good c := by
  apply h.good
  intro y hy hn
  have hq:=h.left
  have hk:=h.toSun.k_pos
  let a:=c.q^2*(1+c.q)
  let d:=c.k*(1+c.q)*(c.q-c.k)
  let e:=c.q*c.k^2
  have ha:0<a:=by unfold a;positivity
  have hz:d^2-4*a*e=c.k^2*(1+c.q)*Balance.u c:=by
    unfold d a e Balance.u Params.k;ring
  have hu:d^2-4*a*e≤0 := by rw [hz];exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hv
  have hw:(-a*y^2+d*y-e)≤0:=by
    apply nonpos_of_mul_nonpos_right (a:=4*a) _ (by positivity)
    linarith only [hu,sq_nonneg (2*a*y-d)]
  have hr:c.q*c.k*y^2*Rock.L c y=c.t^2*(-a*y^2+d*y-e):=by
    unfold Rock.L a d e
    rw [h.C,he,Balance.m₀]
    field_simp;ring
  have hl:Rock.L c y≤0:=nonpos_of_mul_nonpos_right
    (hr.trans_le (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hw)) (by positivity)
  exact sub_neg.mpr ((mul_nonpos_of_nonneg_of_nonpos (by linarith only [hy.1]) hl).trans_lt h.away)
end Equal

end Chambers.Ascend.Dune
