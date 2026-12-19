import ZephyrBrookPeak261
import ZephyrBrookCarry261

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
variable {A B:ℝ}
namespace Strong
variable (h:Strong p A B)
include h
theorem half:p.q≤1/2:=h.short.le.trans (by norm_num)
theorem up:0<A:=h.pos.trans_le h.after
theorem budget:b p A≤B*A:=(h.toHigh.bound h.after).trans (mul_le_mul_of_nonneg_right h.key_le h.up.le)
theorem valid (ht:t∈Icc p.q (1/2)):Light (param (ridge p A B t)):=by
  let k:=choose p t
  let u:=param (ridge p A B t)
  obtain ⟨hw,hθ⟩:=sun_choose h.toHigh ht
  have hq:Sun u:=Arch.sun hw h.up
  have he:u.α=0∧u.β=B*A:=Arch.zeros hw h.up
  have hu:1/u.q≤1/p.q:=one_div_le_one_div_of_le h.left ht.1
  have hb:u.A/u.q≤u.β:=by
    rw [he.2,show u.A/u.q=1/u.q*A by change A/u.q=_;ring]
    exact mul_le_mul_of_nonneg_right (hu.trans h.price) h.up.le
  have hg:=good hq he.1 ((div_pos hq.pos hq.left).trans_le hb) (above hq ht.2 h.triple) (wall hq hb)
  exact high_limit ⟨hg,hθ,he.1⟩ h.triple (hu.trans_lt h.ratio) he.2.le (h.bound _ ht)
theorem climb (hp:Good p) (ht:t∈Icc (b p A) (B*A)):Light (param (Arch.chart p A t)):=by
  let u:=Arch.point p A t
  have hw:Sun u:=Arch.sun h.toSun h.up
  have he:u.α=0∧u.β=t:=Arch.zeros h.toSun h.up
  have hv:u.β≤B*u.A:=he.2.trans_le ht.2
  have hl:=h.toHigh.fine hp h.after
  have hk:=h.toHigh.places h.after
  have hd:Wall u:=by
    intro y hy
    rw [he.2]
    exact (rear_P hl hk.1 hy).trans_le (hk.2.trans_le ht.1)
  have hg:=good hw he.1 (he.2.trans_gt ((h.toHigh.posB h.after).trans_le ht.1)) (above hw h.half h.triple) hd
  have ha:ChamberWeakBound.ceiling u B=ChamberWeakBound.ceiling (choose p p.q) B:=by
    unfold ChamberWeakBound.ceiling ChamberWeakBound.gain Params.θ
    rw [choice h.toSun];rfl
  exact high_limit ⟨hg,h.angle,he.1⟩ h.triple h.ratio hv (ha.trans_le (h.bound _ ⟨le_rfl,h.half⟩))
theorem joins (hw:Light p) (ht:Touch 1 true f (codeP p)):Home f:=by
  have hh:=h.toHigh.carry hw.toGood hw ht h.after
  rw [run,Shelf.record] at hh
  let s:=Icc (b p A) (B*A)
  have hc:Continuous (Arch.chart p A):=by unfold Arch.chart;fun_prop
  have hV:Touch 1 true f (ridge p A B p.q):=by
    rw [starts h.toSun]
    exact route (s:=Arch.chart p A '' s) (isPreconnected_Icc.image _ hc.continuousOn) hh
      ⟨_,⟨le_rfl,h.budget⟩,rfl⟩ (by rintro _ ⟨u,hu,rfl⟩;exact h.climb hw.toGood hu) _ ⟨_,⟨h.budget,le_rfl⟩,rfl⟩
  let v:=ridge p A B (1/2)
  have hT:Touch 1 true f v:=route (isPreconnected_Icc.image _ (ridge_reg (A:=A) (B:=B) h.toHigh)) hV
      ⟨_,⟨le_rfl,h.half⟩,rfl⟩ (by rintro _ ⟨u,hu,rfl⟩;exact h.valid hu) _ ⟨_,⟨h.half,le_rfl⟩,rfl⟩
  have k:Light (param v):=h.valid ⟨h.half,le_rfl⟩
  have hq:1/3<(param v).q:=show (1/3:ℝ)<1/2 by norm_num
  exact Lake.home k.toAir (.inl hq) k.bright.le (by simpa only [Shelf.record] using hT)
end Strong
theorem deep (h:Deep p) (hw:Light p) (ht:Touch 1 true f (codeP p)):Home f:=by
  obtain ⟨A,B,j⟩:=reserve ⟨h,hw.level,hw.away,hw.bright⟩
  exact j.joins hw ht

end Brook

end Zephyr
end Chambers.Ascend.Dune
