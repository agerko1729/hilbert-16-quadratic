import AscendDuneDock261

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
structure Board (c : Params) (m : Plane) (R : ℝ) : Prop extends Still c m where
  top : Top c
  good : m∈c.field.good
  length : 0<R
  stem : Stem c m R
  free : Free c m R
  negD : Δ c m R<0
theorem Board.near {a:Shelf.Site→Plane} (h : Board (param v) (a v) R)
    (ha : AnalyticAt ℝ a v) (ht : (param v).field.trace (a v)=0) :
    ∀ᶠ w in 𝓝 v,(param w).field.eval (a w)=0 → Board (param w) (a w) R := by
  filter_upwards [h.toStill.near ha.continuousAt,h.toStill.bound ha.continuousAt h.length h.free,
    h.toGood.top_near h.top h.safe,h.toStill.good_near ha.continuousAt ht,
    weak_stem h.toGood ha h.zero ht h.stem,
    (Shelf.fixed_ray h.left ha (h.stem _ ⟨h.length,le_rfl⟩) h.zero).eventually_mem (Iio_mem_nhds h.negD)]
    with w hw hb hu hg hc hv he
  exact ⟨hw he,hu,hg he,h.length,hc he,hb,hv⟩


theorem Backing.outer_sign (h : Backing 1 false c m z) (hr : Cross c m x)
    (hy : x<y) (hs : ∀t∈Icc x y,HasRay c.field m t) : Δ c m y<0 := by
  obtain ⟨w,hw,hv⟩ := h.falls
  rw [h.toGlass.ones hw hr] at hv
  by_contra! hn
  obtain ⟨t,ht,h₀,h₁⟩ := find_cross true (f:=Δ c m) hy
    (fun t ht=>((hs t ht).regular h.zero).1.sub analyticAt_id) ⟨(sub_eq_zero.mpr hr.fix).le,hn⟩
  exact (hv t ht.1 ⟨h.zero,h.up,hs _ ht,sub_eq_zero.mp h₀⟩).not_ge h₁
open WideLast (tail tail_le)
theorem Tide.lower (a : Tide 1 false v m) (h : Still (param v) m)
    (r : ℕ→ℝ) (hp : ∀i,Cross (param (a.series i)) (a.mark (a.series i)) (r i))
    (hg : Tendsto r tail (𝓝 x)) (hx : x<y) (hy : Stem (param v) m y)
    (ht : x=0 → (param v).field.trace m=0) : Δ (param v) m y≤0 := by
  have hu : 0≤x := ge_of_tendsto hg (Eventually.of_forall (fun i=>(hp i).ray.pos.le))
  by_contra! hn
  have he:=h.zero
  rw [←a.origin] at he ht hy hn
  have hv := a.curve.mono_left tail_le
  have hc := hv.eventually ((Shelf.fixed_ray h.left a.analytic (hy _ ⟨hu.trans_lt hx,le_rfl⟩) he).eventually_mem (Ioi_mem_nhds hn))
  have hb : ∀ᶠ i in tail, ∀t∈Icc (r i) y,HasRay (param (a.series i)).field (a.mark (a.series i)) t := by
    rcases hu.eq_or_lt with hu|hu
    · filter_upwards [hv.eventually (weak_stem h.toGood a.analytic he (ht hu.symm) hy)] with i hi
      exact (hi (hp i).zero).part (hp i).ray.pos
    filter_upwards [hg.eventually (Ioi_mem_nhds (half_lt_self hu)),
      hv.eventually (Shelf.fixed_band h.left a.analytic (hy.part (half_pos hu)) he)] with i hi hb t ht
    exact hb t ⟨hi.le.trans ht.1,ht.2⟩
  obtain ⟨i,hi,hb,hc⟩ := ((hg.eventually (Iio_mem_nhds hx)).and (hb.and hc)).exists
  obtain ⟨_,hz⟩ := a.places i
  exact (hz.outer_sign (hp i) hi hb).not_ge hc.le

theorem Tide.board (a : Tide 1 false v m) (h : Still (param v) m)
    (hu : Top (param v)) : ∃R,Board (param v) m R := by
  choose r hp using fun i=>(a.places i).choose_spec.toGlass.cross (by decide)
  obtain ⟨x,hx,hk⟩ := a.approach h.toGood h.upper h.zero h.safe r hp
  obtain ⟨R,hR,hS,hF,hD⟩ := h.collar ⟨x,hk⟩
  have hr : x<R := hk.elim (fun hh=>hh.1.symm ▸ hR) (hF _)
  have hd := a.lower h r hp hx hr hS (fun e=>hk.elim (·.2) (fun u=>(u.ray.pos.ne' e).elim))
  have hg : m∈(param v).field.good:=by
    rcases hk with hh|hh
    · exact (h.good_near (a:=fun _=>m) continuousAt_const hh.2).self_of_nhds h.zero
    exact enclosed_good hh.surrounds h.zero
  exact ⟨_,h,hu,hg,hR,hS,hF,hd.lt_of_ne hD⟩

end Chambers.Ascend.Dune
