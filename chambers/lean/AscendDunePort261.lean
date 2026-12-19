import AscendDuneBoard261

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

theorem Board.left_test (h:Board c m R) (ht:0<c.field.trace m) :
    ∃L∈Ioo 0 R, 0<Δ c m L:=by
  obtain ⟨L,hL,hl⟩ := ((show ∀ᶠr in 𝓝[>] (0:ℝ),r∈Ioo 0 R from Ioo_mem_nhdsGT h.length).and
    ((source_sign h.good ht).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨L,hL,hl (h.stem _ ⟨hL.1,hL.2.le⟩)⟩
theorem Board.cross (h:Board c m R) (ht:0<c.field.trace m) : ∃x,Cross c m x := by
  obtain ⟨L,hL,hp⟩:=h.left_test ht
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc' hL.2.le (Duets.span_cont h.zero (h.stem.part hL.1))
    ⟨h.negD.le,hp.le⟩
  exact ⟨x,h.zero,h.upper,h.stem _ ⟨hL.1.trans_le hx.1,hx.2⟩,sub_eq_zero.mp he⟩
theorem Board.around {a:Shelf.Site→Plane} (h : Board (param v) (a v) R)
    (ha : AnalyticAt ℝ a v) (ht : 0≤(param v).field.trace (a v)) :
    ∀ᶠ w in 𝓝 v,(param w).field.eval (a w)=0 → Board (param w) (a w) R := by
  rcases ht.eq_or_lt with ht|ht
  · exact h.near ha ht.symm
  obtain ⟨L,hL,hp⟩:=h.left_test ht
  filter_upwards [h.toStill.near ha.continuousAt,h.toStill.bound ha.continuousAt h.length h.free,
    h.toGood.top_near h.top h.safe,Shelf.fixed_band h.left ha (h.stem.part hL.1) h.zero,
    (Shelf.fixed_ray h.left ha (h.stem _ ⟨hL.1,hL.2.le⟩) h.zero).eventually_mem (Ioi_mem_nhds hp),
    (Shelf.fixed_ray h.left ha (h.stem _ ⟨h.length,le_rfl⟩) h.zero).eventually_mem (Iio_mem_nhds h.negD)]
    with w hw hb hu hc hl hv he
  obtain ⟨x,hx,hfix⟩ := intermediate_value_Icc' hL.2.le (Duets.span_cont he hc) ⟨hv.le,hl.le⟩
  have hr : Cross (param w) (a w) x := ⟨he,(hw he).upper,hc _ hx,sub_eq_zero.mp hfix⟩
  obtain ⟨r,hr',hs⟩:=Duets.longer hr
  refine ⟨hw he,hu,enclosed_good hr.surrounds he,h.length,?_,hb,hv⟩
  intro t ht
  rcases le_total t L with hh|hh
  · exact hs t ⟨ht.1,(hh.trans hx.1).trans hr'.le⟩
  exact hc t ⟨hh,ht.2⟩

end Chambers.Ascend.Dune
