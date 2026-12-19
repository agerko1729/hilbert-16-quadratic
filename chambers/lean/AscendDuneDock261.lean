import AscendDuneTop261
import AscendDuneCollar261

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

structure Dock (c : Params) (m : Plane) (R : ℝ) : Prop extends Still c m where
  top : Top c
  good : m∈c.field.good
  length : 0<R
  stem : Stem c m R
  free : Free c m R
  posD : 0<Δ c m R

theorem Still.good_near {a:Shelf.Site→Plane} (h : Still (param v) (a v))
    (ha : ContinuousAt a v) (ht : (param v).field.trace (a v)=0) :
    ∀ᶠ w in 𝓝 v,(param w).field.eval (a w)=0 → a w∈(param w).field.good := by
  have hg := Chambers.Hopf.zeroTrace ((trace ..).symm.trans ht) (h.pure _ ((evalu ..).symm.trans h.zero))
  have hd := (Shelf.works h.left).prodMk ha
  filter_upwards [(Chambers.Hopf.params.continuousAt.comp hd).eventually
    (FourCycles.Confinement.Hopf.near_good hg)] with w hw hz
  simp only [Function.comp_apply,FourCycles.Flow.field_coefficients,model_field] at hw
  exact hw hz

theorem Dock.near {a:Shelf.Site→Plane} (h : Dock (param v) (a v) R)
    (ha : AnalyticAt ℝ a v) (ht : (param v).field.trace (a v)=0) :
    ∀ᶠ w in 𝓝 v,(param w).field.eval (a w)=0 → Dock (param w) (a w) R := by
  filter_upwards [h.toStill.near ha.continuousAt,h.toStill.bound ha.continuousAt h.length h.free,
    h.toGood.top_near h.top h.safe,h.toStill.good_near ha.continuousAt ht,
    weak_stem h.toGood ha h.zero ht h.stem,
    (Shelf.fixed_ray h.left ha (h.stem _ ⟨h.length,le_rfl⟩) h.zero).eventually_mem (Ioi_mem_nhds h.posD)]
    with w hw hb hu hg hc hv he
  exact ⟨hw he,hu,hg he,h.length,hc he,hb,hv⟩

theorem Tide.docked (a : Tide 1 true v m) (h : Still (param v) m) (ht : (param v).field.trace m=0)
    (hu : Top (param v)) : ∃R,Dock (param v) m R := by
  obtain ⟨R,hR,hS,hF,hD⟩ := h.collar ⟨0,.inl ⟨rfl,ht⟩⟩
  choose r hp using fun i=>(a.places i).choose_spec.toGlass.cross (by decide)
  obtain ⟨x,hx,hk⟩ := a.approach h.toGood h.upper h.zero h.safe r hp
  have hr : x<R := hk.elim (fun hh=>hh.1.symm ▸ hR) (hF _)
  have hd := a.height h.toGood h.zero ht r hp hx hr hS
  have hg := h.good_near (a:=fun _=>m) continuousAt_const ht
  exact ⟨_,h,hu,hg.self_of_nhds h.zero,hR,hS,hF,hd.lt_of_ne hD.symm⟩

theorem Dock.cross (h : Dock c m R) (ht : c.field.trace m<0) : ∃x,Cross c m x := by
  obtain ⟨L,hL,hl⟩ := ((show ∀ᶠr in 𝓝[>] (0:ℝ),r∈Ioo 0 R from Ioo_mem_nhdsGT h.length).and
    ((sink_sign ⟨h.good,ht⟩).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hL.2.le (Duets.span_cont h.zero (h.stem.part hL.1))
    ⟨(hl (h.stem _ ⟨hL.1,hL.2.le⟩)).le,h.posD.le⟩
  exact ⟨x,h.zero,h.upper,h.stem _ ⟨hL.1.trans_le hx.1,hx.2⟩,sub_eq_zero.mp he⟩

end Chambers.Ascend.Dune
