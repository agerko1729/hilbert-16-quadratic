import AscendDuneDirectionBounds261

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

namespace Channel
open Dune.Stream (lo hi)
open Bautin.Sky (Mismatch)
variable {t:ℝ}

structure Lane (c:Params) : Prop extends Sun c where
  turn:c.θ<0
  trace:c.α≤0
  away:0<c.β
namespace Lane
variable (h:Lane c)
include h
theorem angled (hy:y≠0) (hr:0≤curve c y) : y*slope c y<c.R y:=by
  have hq:=h.left
  have hk:=h.right
  have hv := (curve_eq h.range hy).symm ▸ hr
  have hh := nonneg_of_mul_nonneg_right hv (show 0<(1-c.q)*(1+2*c.q)^2*y^2 by positivity)
  have hθ:=mul_nonpos_of_nonpos_of_nonneg h.turn.le (sq_nonneg y)
  unfold Positive.correction at hh
  linarith only [hh,hθ,h.trace,mul_neg_of_neg_of_pos (sub_neg.mpr (h.turn.trans h.away)) h.pos]
theorem high (hw:0≤lo c) (hy:c.A≤y) (he:c.R y=0):slope c y<0:=by
  have hp:=h.pos.trans_le hy
  unfold lo Params.k at hw
  have hu:=h.angled hp.ne' (curve_right h.pos h.left h.right (by linarith only [hw]) hy)
  rw [he] at hu
  exact neg_of_mul_neg_right hu hp.le
theorem low (hw:0≤hi c) (hy:y≤ -1) (he:c.R y=0):0<slope c y:=by
  have hp:y<0:=by linarith
  unfold hi Params.k at hw
  have hu:=h.angled hp.ne (curve_left h.pos h.left h.right (by linarith only [hw]) hy)
  rw [he] at hu
  exact pos_of_mul_neg_right hu hp.le
theorem close (hl: -1≤y) (hu:y<c.A) (hn:y≠0) (hw:Rock.L c y≤c.θ) : 0<c.R y:=by
  rw [Stream.force h.toSun hn]
  have hh:0≤1+y:=by linarith
  have hd:Stream.P c y<c.β:=(mul_nonpos_of_nonneg_of_nonpos hh (hw.trans h.turn.le)).trans_lt h.away
  exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg h.trace hh).trans_lt
    (mul_pos_of_neg_of_neg (sub_neg.mpr hu) (sub_neg.mpr hd)))
theorem front (hl:0≤lo c):Stream.Entry c:=
  ⟨fun _ hy hv=>h.close (by linarith) hv hy.ne' (Stream.front h.toSun hl hy),h.high hl le_rfl⟩
theorem rear (hu:0≤hi c):Stream.Exit c:=
  fun _ hy hv=>h.close hy (hv.trans h.pos) hv.ne (Stream.rear h.toSun hu hv)
theorem center (hl:lo c≤0):Rock.K c c.A<0:=by
  have ha:=h.pos
  have he:=Stream.angle h.toSun
  have hq:=h.left
  have hk:=h.toSun.k_pos
  have hp:c.k*Stream.U₁ c=c.k*c.A^2*c.θ+c.t^2*lo c*(c.k-c.q*c.A):=by
    unfold lo Stream.U₁ Params.k at *
    linear_combination -c.A^2*he
  have hh:0<c.k-c.q*c.A:=by unfold lo at hl;linarith only [hl,ha]
  have hn:c.k*Stream.U₁ c<0:=by
    rw [hp]
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (by positivity) h.turn)
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hl) hh.le)
  rw [←Stream.center h.toSun] at hn
  exact neg_of_mul_neg_right (neg_of_mul_neg_right hn hk.le) (sq_nonneg _)
theorem out (hy:c.A<y) (he:c.R y=0):slope c y<0:=by
  rcases le_total 0 (lo c) with hh|hh
  · exact h.high hh hy.le he
  have hp:=h.pos.trans hy
  have hn:=Stream.decrease h.toSun h.pos hy
  have hd:=neg_of_mul_neg_right (hn.trans_le (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (h.center hh).le)) (sq_nonneg y)
  rw [Stream.force h.toSun hp.ne'] at he
  have ha:=mul_nonpos_of_nonpos_of_nonneg h.trace (add_pos zero_lt_one h.pos).le
  have hb:Stream.P c y-c.β-c.α≤0:=nonpos_of_mul_nonpos_right (a:=y-c.A) (by linarith only [ha,he]) (sub_pos.mpr hy)
  rw [Stream.rise h.toSun hp.ne']
  linarith only [hb,mul_neg_of_pos_of_neg (sub_pos.mpr hy) hd]
end Lane
end Channel

end Chambers.Ascend.Dune
