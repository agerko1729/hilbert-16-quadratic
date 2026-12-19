import AscendDuneTide261
import EndpointMotion261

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
open WideLast (tail tail_le)
theorem gap_derivs {P : ℝ → ℝ} (h : AnalyticAt ℝ P x) :
    deriv (P-id) x = deriv P x - 1 ∧ deriv (deriv (P-id)) x = iteratedDeriv 2 P x := by
  have he : deriv (P-id) =ᶠ[𝓝 x] fun y => deriv P y - 1 := by
    filter_upwards [h.eventually_analyticAt] with y hy
    exact (hy.differentiableAt.hasDerivAt.sub (hasDerivAt_id _)).deriv
  refine ⟨he.eq_of_nhds,?_⟩
  rw [he.deriv_eq,(h.deriv.differentiableAt.hasDerivAt.sub_const 1).deriv,
    iteratedDeriv_succ (n := 1),iteratedDeriv_one]


theorem descent (hx : Cross c m x) (hn : deriv (Δ c m) x≤0)
    (hd : deriv (rayReturn c.field m) x=1 → iteratedDeriv 2 (rayReturn c.field m) x<0) :
    ∃y,x<y ∧ Duets.Stem c m y ∧ Δ c m y<0 := by
  have ha := (hx.ray.regular hx.zero).1
  have hh := gap_derivs ha
  change deriv (Δ c m) x=_ ∧ deriv (deriv (Δ c m)) x=_ at hh
  have hv : ∀ᶠ y in 𝓝[>] x,Δ c m y<0 :=
    FourCycles.DoubleParams.Deformation.right_negative (ha.sub analyticAt_id)
      (sub_eq_zero.mpr hx.fix) hn (fun hz=>hh.2.trans_lt (hd (sub_eq_zero.mp (hh.1.symm.trans hz))))
  obtain ⟨R,hR,h₁⟩ := Duets.longer hx
  obtain ⟨y,hy,hz⟩ := (hv.and (Ioo_mem_nhdsGT hR)).exists
  exact ⟨y,hz.1,fun _ ht=>h₁ _ ⟨ht.1,ht.2.trans hz.2.le⟩,hy⟩

theorem Tide.protect (a : Tide 1 true v m) (h : Good (param v))
    (hr : Cross (param v) m x) (ht : x<y) (hy : Duets.Stem (param v) m y)
    (r : ℕ→ℝ) (hp : ∀i,Cross (param (a.series i)) (a.mark (a.series i)) (r i))
    (hg : Tendsto r tail (𝓝 x)) : 0≤Δ (param v) m y := by
  by_contra! hn
  let L:=x/2
  have hl : 0<L := half_pos hr.ray.pos
  have hx : L<x := half_lt_self hr.ray.pos
  have he := hr.zero
  rw [←a.origin] at he hy hn
  have hv := a.curve.mono_left tail_le
  have hb := hv.eventually (Shelf.fixed_band h.left a.analytic (hy.part hl) he)
  have hc := hv.eventually ((Shelf.fixed_ray h.left a.analytic (hy _ ⟨hr.ray.pos.trans ht,le_rfl⟩) he).eventually_mem (Iio_mem_nhds hn))
  obtain ⟨i,hi,hb,hc⟩ := ((hg.eventually (Ioo_mem_nhds hx ht)).and (hb.and hc)).exists
  obtain ⟨z,hz⟩ := a.places i
  have hh := hz.right_sign (hp i) hi.2 (fun _ hu=>hb _ ⟨hi.1.le.trans hu.1,hu.2⟩)
  exact hh.not_ge hc.le

theorem Tide.positive (a : Tide 1 true v m) (h : Good (param v))
    (hn : ¬circuit (model (param v))) (hy : 0<m.2) (hz : (param v).field.eval m=0)
    (ht : (param v).field.trace m ≠ 0) (hr : FourCycles.One.Stable.Neutral (param v)) :
    ∃x,Cross (param v) m x ∧ 0<deriv (Δ (param v) m) x := by
  choose r hp using fun i=>(a.places i).choose_spec.toGlass.cross (by decide)
  obtain ⟨x,hx,hk⟩ := a.approach h hy hz hn r hp
  have he := hk.resolve_left fun hu=>ht hu.2
  refine ⟨x,he,?_⟩
  by_contra! hu
  obtain ⟨y,hy,hs,hw⟩ := descent he hu (hr _ _ he)
  exact hw.not_ge (a.protect h he hy hs r hp hx)
end Chambers.Ascend.Dune
