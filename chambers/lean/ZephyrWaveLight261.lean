import ZephyrWaveZero261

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
variable {p:Params} {s w:ℝ}

namespace Tidepool
open Stream (P)
open Stream.Rill
open Arch.Arc.Loom (Scene)
open Slope (Peak)
open Slope.Ridge (pay)
variable {u d:Base} {t e T:ℝ} {i:Plane}
variable {b:Dike.Grid c}
theorem weak_point (w:Bay p m) (a:Basin.Area p) (ht:p.field.trace m=0)
    (hb:NearStone f p x) (hv:x=0∨Cross p m x):p.α=0∧Ascend.score p=0:=by
  obtain ⟨hm,r⟩:=joined w ht a
  subst m
  obtain ⟨k⟩:=Arch.Arc.Loom.scene r.toSun w.upper r.zero r.positive
  refine ⟨r.pole,le_antisymm ?_ (nonneg a)⟩
  by_contra! hs
  rcases hv with rfl|hx
  · exact vanished r hs k hb
  obtain ⟨y,hy,hd⟩:=Basin.positive_test ((evalu ..).symm.trans r.zero) ((trace ..).symm.trans r.weak)
    ((determinant ..).symm.trans_gt r.positive) (Brook.pos_first r hs) hx.ray.pos
  exact hd.not_ge (hb.low k r.toSun hx y hy.1 hy.2)
theorem weak_home (he:Buffer c b.T e) (hb:Approach f b e u x) (w:Bay (Stream.Rill.body c u) m)
    (a:Basin.Area (Stream.Rill.body c u)) (ht:(Stream.Rill.body c u).field.trace m=0) (hv:x=0∨Cross (Stream.Rill.body c u) m x):Home f:=by
  let p:=Stream.Rill.body c u
  obtain ⟨hα,hs⟩:=weak_point w a ht hb.stone hv
  have hg:p.A<b.T:=by
    apply lt_trans (b:=p.k/p.q) _ b.radius
    rw [lt_div_iff₀ w.region.left]
    by_contra! hn
    have hk:0≤p.q*p.A-p.k:=by linarith only [hn]
    have hh:0<(p.q*p.A-p.k)*p.β+p.k*(1+p.A)^2*p.θ:=
      add_pos_of_nonneg_of_pos (mul_nonneg hk (a.theta.trans a.back).le)
        (mul_pos (mul_pos w.region.k_pos (sq_pos_of_pos (add_pos zero_lt_one w.region.pos))) a.theta)
    exact hh.ne' hs
  have h:=Braid.good w.region a ((hb.soft w.region).exit w.region he.step hg)
  exact Cliff.home ⟨h,a.theta,hα⟩ a hs hb.stone.touch
theorem cool_mark (w:Bay p m) (a:Basin.Area p):p.field.trace m≤0:=by
  have hh:p.R p.A≤0:=by
    rw [Stream.start w.region];exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr a.alpha) (add_pos zero_lt_one w.region.pos).le
  have hg:m.2≤p.A:=le_of_not_gt (fun hn=>hh.not_gt ((w.sign_R w.region.pos).1.mpr hn))
  rw [(station w.region w.zero).2.2.2.2,Params.h]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hg) (by linarith only [w.upper])) w.upper.le
end Tidepool

end Zephyr
end Chambers.Ascend.Dune
