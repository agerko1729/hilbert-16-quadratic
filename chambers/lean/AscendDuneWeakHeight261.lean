import AscendDuneSinkWeak261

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

open Duets (Stem)
open WideLast (tail tail_le)

theorem weak_stem {a:Shelf.Site→Plane} (h : Good (param v)) (ha : AnalyticAt ℝ a v)
    (he : (param v).field.eval (a v)=0) (ht : (param v).field.trace (a v)=0) (hy : Stem (param v) (a v) y) :
    ∀ᶠ w in 𝓝 v,(param w).field.eval (a w)=0 → Stem (param w) (a w) y := by
  have hz := h.pure _ ((evalu ..).symm.trans he)
  have hu := Chambers.Hopf.zeroTrace ((trace _ _).symm.trans ht) hz
  obtain ⟨H⟩ := hu.sectionFlow
  obtain ⟨r,hr,hh⟩ := prod_radius (FourCycles.Confinement.Hopf.hasRay H hu)
  have hd := (Shelf.works h.left).prodMk ha.continuousAt
  filter_upwards [(Chambers.Hopf.params.continuousAt.comp hd).eventually hh,Shelf.fixed_band h.left ha (hy.part hr) he]
    with w hw hR h₀ t ht
  rcases lt_or_ge t r with hv|hv
  · simp only [Function.comp_apply,FourCycles.Flow.field_coefficients,model_field] at hw
    exact hw t (by rwa [abs_of_pos ht.1]) h₀ ht.1
  exact hR _ ⟨hv,ht.2⟩

def UpEnd (c : Params) (m : Plane) (x : ℝ) :=
  (x=0 ∨ Cross c m x ∧ 0<deriv (Δ c m) x) ∧ ∀y,x<y→Stem c m y→0≤Δ c m y

theorem UpEnd.pos {x : ℝ} (h : UpEnd c m x) (hn : FourCycles.One.Stable.Neutral c)
    (hy : x≤y) (hr : Cross c m y) : 0<deriv (Δ c m) y := by
  by_contra! hg
  obtain ⟨t,ht,hs,hw⟩ := descent hr hg (hn _ _ hr)
  exact hw.not_ge (h.2 _ (hy.trans_lt ht) hs)

theorem Tide.height (a : Tide 1 true v m) (h : Good (param v))
    (he : (param v).field.eval m=0) (ht : (param v).field.trace m=0)
    (r : ℕ→ℝ) (hp : ∀i,Cross (param (a.series i)) (a.mark (a.series i)) (r i))
    (hg : Tendsto r tail (𝓝 x)) (hx : x<y) (hy : Stem (param v) m y) : 0≤Δ (param v) m y := by
  have hu : 0≤x := ge_of_tendsto hg (Eventually.of_forall (fun i=>(hp i).ray.pos.le))
  by_contra! hn
  rw [←a.origin] at he ht hy hn
  have hv := a.curve.mono_left tail_le
  have hb := hv.eventually (weak_stem h a.analytic he ht hy)
  have hc := hv.eventually ((Shelf.fixed_ray h.left a.analytic (hy _ ⟨hu.trans_lt hx,le_rfl⟩) he).eventually_mem (Iio_mem_nhds hn))
  obtain ⟨i,hi,hb,hc⟩ := ((hg.eventually (Iio_mem_nhds hx)).and (hb.and hc)).exists
  obtain ⟨_,hz⟩ := a.places i
  exact (hz.right_sign (hp i) hi ((hb hz.zero).part (hp i).ray.pos)).not_ge hc.le

theorem Tide.witness (a : Tide 1 true v m) (h : Good (param v))
    (he : (param v).field.eval m=0) (ht : (param v).field.trace m=0) (hy : 0<m.2)
    (hc : ¬circuit (model (param v))) (hn : FourCycles.One.Stable.Neutral (param v)) :
    ∃x,UpEnd (param v) m x := by
  choose r hp using fun i=>(a.places i).choose_spec.toGlass.cross (by decide)
  obtain ⟨x,hx,hk⟩ := a.approach h hy he hc r hp
  have hz : ∀y,x<y→Stem (param v) m y→0≤Δ (param v) m y :=
    fun _ hy hs=>a.height h he ht r hp hx hy hs
  refine ⟨x,?_,hz⟩
  rcases hk with hh|hh
  · exact Or.inl hh.1
  right
  refine ⟨hh,?_⟩
  by_contra! hd
  obtain ⟨y,hy,hs,hw⟩ := descent hh hd (hn _ _ hh)
  exact hw.not_ge (hz y hy hs)
end Chambers.Ascend.Dune
