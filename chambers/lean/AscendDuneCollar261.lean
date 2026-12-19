import AscendDuneDrySink261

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

structure Still (c : Params) (m : Plane) : Prop extends Good c where
  safe : ¬circuit (model c)
  zero : c.field.eval m=0
  upper : 0<m.2

theorem Still.compact (h : Still c m) : IsCompact (Limits c m) := by
  apply isCompact_iff_ultrafilter_le_nhds.mpr
  intro l hl
  have he : ∀ᶠr in (l:Filter ℝ), (r=0 ∧ c.field.trace m=0) ∨ Cross c m r := le_principal_iff.mp hl
  rcases Ultrafilter.eventually_or.mp he with hh|hh
  · exact ⟨0,.inl ⟨rfl,hh.exists.choose_spec.2⟩,
      (show Tendsto id l (𝓝 (0:ℝ)) from tendsto_const_nhds.congr' (hh.mono (fun _ hk => hk.1.symm)))⟩
  obtain ⟨x,hx,hm⟩ := limit_cross (q:=fun _ => c) (a:=fun _ => m) (v:=id) tendsto_const_nhds tendsto_const_nhds h.toSun h.pure h.safe h.zero h.upper hh
  exact ⟨x,hm,hx⟩


theorem Still.small (h : Still c m) (ht : c.field.trace m=0) : ∃R,0<R ∧ Stem c m R := by
  have hd := h.pure _ ((evalu ..).symm.trans h.zero)
  have hu := Chambers.Hopf.zeroTrace ((trace _ _).symm.trans ht) hd
  obtain ⟨H⟩ := hu.sectionFlow
  obtain ⟨r,hr,hh⟩ := prod_radius (FourCycles.Confinement.Hopf.hasRay H hu)
  refine ⟨r/2,half_pos hr,fun t ht=>?_⟩
  have hv := hh.self_of_nhds
  simp only [FourCycles.Flow.field_coefficients,model_field] at hv
  exact hv t (by rw [abs_of_pos ht.1];exact ht.2.trans_lt (half_lt_self hr)) h.zero ht.1

theorem Still.collar (h : Still c m) (hn : (Limits c m).Nonempty) :
    ∃R,0<R ∧ Stem c m R ∧ Free c m R ∧ Δ c m R≠0 := by
  obtain ⟨x,hx,hv⟩ := h.compact.exists_isGreatest hn
  obtain ⟨R,hr,hs⟩ : ∃R,x<R ∧ Stem c m R := by
    rcases hx with ⟨rfl,ht⟩|hx
    · exact h.small ht
    exact Duets.longer hx
  have hp : 0<R := hx.elim (fun he => he.1 ▸ hr) (fun he => he.ray.pos.trans hr)
  have hu : Free c m R := fun t ht => (hv (.inr ht)).trans_lt hr
  exact ⟨R,hp,hs,hu,fun e => lt_irrefl _ (hu R ⟨h.zero,h.upper,hs _ ⟨hp,le_rfl⟩,sub_eq_zero.mp e⟩)⟩


theorem Still.near {a:Shelf.Site→Plane} (h : Still (param v) (a v)) (ha : ContinuousAt a v) :
    ∀ᶠ w in 𝓝 v,(param w).field.eval (a w)=0 → Still (param w) (a w) := by
  have hd := Limit.simple_no_circuit (fun _ he=>(h.pure _ he).ne') h.toSun.infinity h.safe
  filter_upwards [h.toGood.near,(Shelf.works h.left).eventually hd,ha.snd.eventually_mem (Ioi_mem_nhds h.upper)]
    with w hg hc hu he
  exact ⟨hg,hc,he,hu⟩

theorem Still.bound {a:Shelf.Site→Plane} (h : Still (param v) (a v)) (ha : ContinuousAt a v)
    (hr : 0<R) (hv : Free (param v) (a v) R) :
    ∀ᶠ w in 𝓝 v,Free (param w) (a w) R := by
  apply Filter.mem_iff_ultrafilter.mpr
  intro l hl
  by_contra hn
  change ¬∀ᶠ w in (l:Filter Shelf.Site),∀x,Cross (param w) (a w) x → x<R at hn
  have hh := Ultrafilter.eventually_not.mpr hn
  push Not at hh
  obtain ⟨r,hx⟩ := hh.choice
  obtain ⟨x,he,hm⟩ := limit_cross ((Shelf.works h.left).tendsto.mono_left hl) (ha.tendsto.mono_left hl)
    h.toSun h.pure h.safe h.zero h.upper (hx.mono fun _ ht=>ht.1)
  have hk := ge_of_tendsto he (hx.mono fun _ ht => ht.2)
  rcases hm with ⟨rfl,_⟩|hm
  · exact hr.not_ge hk
  exact (hv _ hm).not_ge hk

end Chambers.Ascend.Dune
