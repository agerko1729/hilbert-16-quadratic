import ZephyrBrookLight261
import ZephyrCap261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {q0 : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c : Params} {z : Plane} 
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

open Bautin.Sky (Tent res off g)
local notation "δ₀" => Bautin.Sky.dip
namespace Zephyr
variable {p d:Params} {s w:ℝ}

namespace Brook
open Stream.Rill
variable {t:ℝ}
theorem wall (h:Sun p) (hb:p.A/p.q≤p.β):Wall p:=by
  intro y hy
  have hA:=h.pos
  have hq:=h.left
  have hu:=hy.2
  have hn:=mul_pos (neg_pos.mpr hu) (sub_pos.mpr h.right)
  have ht:0<p.t:=by unfold Params.t;positivity
  have ht':p.t<1:=by unfold Params.t;exact inv_lt_one_of_one_lt₀ (by linarith only [hq])
  have he:(1+p.q)*(1-p.A)*y-p.q*p.A < p.A*(y^2/p.q):=by
    rw [←mul_div_assoc,lt_div_iff₀ hq]
    have hv:0<(1+p.q)*(-y):=mul_pos (add_pos zero_lt_one hq) (neg_pos.mpr hu)
    linarith only [mul_pos (mul_pos hA hq) hn,mul_pos hq hv,mul_nonneg hA.le (sq_nonneg (p.q+y))]
  have hz:p.t^2*((1+p.q)*(1-p.A)*y-p.q*p.A)/y^2 < p.A/p.q:=by
    rw [div_lt_iff₀ (sq_pos_of_neg hu)]
    apply (mul_lt_mul_of_pos_left he (sq_pos_of_pos ht)).trans_le
    rw [show p.A/p.q*y^2=p.A*(y^2/p.q) by ring]
    exact mul_le_of_le_one_left (by positivity) (by nlinarith only [ht,ht'])
  have hB:0<p.A/p.q:=div_pos hA hq
  refine lt_of_lt_of_le ?_ hb
  by_cases hi:Rock.L p y≤0
  · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith only [hy.1]) hi).trans_lt hB
  apply (mul_le_of_le_one_left (le_of_not_ge hi) (by linarith only [hu])).trans_lt
  unfold Rock.L;linarith only [h.down,hz]
theorem high_limit {B:ℝ} (h:Air p) (hA:3<p.A) (hB:1/p.q<p.A)
    (hK:p.β≤B*p.A) (hL:ChamberWeakBound.ceiling p B≤p.A):Light p:=by
  have hp:0<p.q*p.A-p.k:=by
    unfold Params.k;linarith only [(div_lt_iff₀ h.left).mp hB,h.left]
  have ht:=h.angle
  have hk:=h.k_pos
  have hb:=h.away
  apply pale h
  · unfold Ascend.score;positivity
  by_contra hn
  exact (ChamberWeakBound.ceiling_of_match h.pos h.left h.right h.angle h.away h.level hn hK).not_ge hL

theorem above (h:Sun p) (hq:p.q≤1/2) (hA:3<p.A):0<X p p.A:=by
  unfold X Params.k
  linarith only [mul_lt_mul_of_pos_left hA (sub_pos.mpr h.right),hq]
theorem route {s:Set Shelf.Site} (hs:IsPreconnected s) (ht:Touch 1 true f v) (hv:v∈s)
    (hk:∀w∈s,Light (param w)):∀w∈s,Touch 1 true f w:=by
  apply ht.spread hs hv
  intro w hw
  have he:=hk w hw
  exact ⟨by simpa only [Shelf.record] using he.toAir.height,fun _=>by simpa only [Shelf.record] using he.here⟩

end Brook

end Zephyr
end Chambers.Ascend.Dune
