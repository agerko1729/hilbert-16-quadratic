import AscendDuneBraidPin261
import AscendDuneRillFloor261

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
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D

namespace Braid
open FourCycles Confinement Restoration One.Stable
open Arch.Arc.Loom
open Basin (Area)
variable {p:Params} {s t:ℝ} {v:Shelf.Site}
variable {R:ℝ}
theorem left_test (h:Dock c m R) (ht:c.field.trace m<0) :
    ∃L∈Ioo 0 R, Δ c m L<0:=by
  obtain ⟨L,hL,hl⟩ := ((show ∀ᶠr in 𝓝[>] (0:ℝ),r∈Ioo 0 R from Ioo_mem_nhdsGT h.length).and
    ((sink_sign ⟨h.good,ht⟩).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨L,hL,hl (h.stem _ ⟨hL.1,hL.2.le⟩)⟩
theorem around {a:Shelf.Site→Plane} (h : Dock (param v) (a v) R)
    (ha : AnalyticAt ℝ a v) (ht : (param v).field.trace (a v)≤0) :
    ∀ᶠ w in 𝓝 v,(param w).field.eval (a w)=0 → Dock (param w) (a w) R := by
  rcases ht.eq_or_lt with ht|ht
  · exact h.near ha ht
  obtain ⟨L,hL,hp⟩:=left_test h ht
  filter_upwards [h.toStill.near ha.continuousAt,h.toStill.bound ha.continuousAt h.length h.free,
    h.toGood.top_near h.top h.safe,Shelf.fixed_band h.left ha (h.stem.part hL.1) h.zero,
    (Shelf.fixed_ray h.left ha (h.stem _ ⟨hL.1,hL.2.le⟩) h.zero).eventually_mem (Iio_mem_nhds hp),
    (Shelf.fixed_ray h.left ha (h.stem _ ⟨h.length,le_rfl⟩) h.zero).eventually_mem (Ioi_mem_nhds h.posD)]
    with w hw hb hu hc hl hv he
  obtain ⟨x,hx,hfix⟩ := intermediate_value_Icc hL.2.le (Duets.span_cont he hc) ⟨hl.le,hv.le⟩
  have hr : Cross (param w) (a w) x := ⟨he,(hw he).upper,hc _ hx,sub_eq_zero.mp hfix⟩
  obtain ⟨r,hr',hs⟩:=Duets.longer hr
  refine ⟨hw he,hu,enclosed_good hr.surrounds he,h.length,?_,hb,hv⟩
  intro t ht
  rcases le_total t L with hh|hh
  · exact hs t ⟨ht.1,(hh.trans hx.1).trans hr'.le⟩
  exact hc t ⟨hh,ht.2⟩

theorem no_descends (h:Dock c m R) : ¬Descends c m := by
  rintro ⟨y,hy,hc⟩
  have hs:=h.stem.part hy.ray.pos
  obtain ⟨t,ht,h₀,h₁⟩ := find_cross true (f:=Δ c m) (h.free _ hy)
    (fun t ht=>((hs t ht).regular h.zero).1.sub analyticAt_id) ⟨(sub_eq_zero.mpr hy.fix).le,h.posD.le⟩
  exact (hc t ht.1 ⟨h.zero,h.upper,hs _ ht,sub_eq_zero.mp h₀⟩).not_ge h₁

theorem no_dock (h:Dock p m R) (hi:p.field.trace m≤0) (ht:Touch 2 true f (codeP p)):False:=by
  obtain ⟨a⟩:=scene h.toSun h.upper h.zero (good_det h.good)
  have he:Dock (param (codeP p)) (a.mark (codeP p)) R:=by simpa [a.point]
  obtain ⟨v,⟨z,_,hz⟩,hh,hK⟩:=(ht.rig.and_eventually
    ((around he a.smooth (by simpa [a.point])).and a.solved)).exists
  have hh:=hh hK
  rw [hh.toSun.upper_eq hh.pure hh.upper hh.zero hz.up hz.zero] at hz
  exact no_descends hh hz.falls₂
theorem board (h:Still p m) (hh:Top p) (hg:m∈p.field.good) (hi:p.field.trace m≤0)
    (ht:Touch 2 true f (codeP p)) (hn:(Duets.Limits p m).Nonempty):∃R,Board p m R:=by
  obtain ⟨R,hR,hS,hF,hD⟩:=h.collar hn
  rcases lt_or_gt_of_ne hD with he|he
  swap
  · exact (no_dock ⟨h,hh,hg,hR,hS,hF,he⟩ hi ht).elim
  exact ⟨R,h,hh,hg,hR,hS,hF,he⟩

theorem Pin.outer (h:Pin f p m x):∃R,Board p m R:=
  board ⟨h.toGood,h.safe,h.edge.zero,h.edge.pos⟩ (top h.toGood h.small)
    (enclosed_good h.edge.surrounds h.edge.zero) h.cold.le h.touch ⟨_,.inr h.edge⟩

end Braid
end Chambers.Ascend.Dune
