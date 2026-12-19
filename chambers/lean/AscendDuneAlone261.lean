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
theorem Good.all_near (h : Good c) (he : Top c) (hc : ¬circuit (model c)) :
    ∀ᶠ w in 𝓝 (model c), ∀G,(field w).PeriodicOrbit G→G⊆upperHalfPlane := by
  apply Filter.mem_iff_ultrafilter.mpr
  intro l hl
  by_contra hn
  have hb := Ultrafilter.eventually_not.mpr hn
  have ha : ∀ᶠw in (l : Filter Coeff), ∃z : Plane,z.2≤0 ∧
      ∃G,(field w).PeriodicOrbit G ∧ z∈G ∧ Lift.up '' G⊆univ := by
    filter_upwards [hb] with w hw
    change ¬∀G,(field w).PeriodicOrbit G→∀z∈G,0<z.2 at hw
    push Not at hw
    obtain ⟨G,hG,z,hz,ht⟩ := hw
    exact ⟨z,ht,G,hG,hz,subset_univ _⟩
  obtain ⟨r,hr⟩ := ha.choice
  obtain ⟨z,hz,hh⟩ := Limit.periodic_within isClosed_univ (tendsto_id.mono_left hl)
    (fun _ he=>(h.pure _ he).ne') h.toSun.infinity (by rintro ⟨N,_⟩;exact hc (Duets.real_circuit N))
    (hr.mono fun _ hw=>hw.2)
  have ht := le_of_tendsto hz.snd_nhds (hr.mono fun _ hw=>hw.1)
  rcases hh with hh|⟨G,hG,hz⟩
  · exact ht.not_gt (h.high hh.1 hh.2)
  rw [model_field] at hG
  exact ht.not_gt (he hG hz)


theorem Still.unique_near (h : Still c m) :
    ∀ᶠ g in 𝓝 (model c), vel g m=0 → ∀x:Plane,0<x.2→vel g x=0→x=m := by
  have hf : LeadingRegular (model c) := by
    intro x hx he
    exact h.toSun.infinity ⟨x,hx,by simp [ang,he],.inl he⟩
  obtain ⟨R,_,hR⟩ := Zeros.uniform_bound hf
  have he := (evalu ..).symm.trans h.zero
  obtain ⟨a,ha⟩:=Zeros.branch_exists he (h.pure _ he).ne'
  have hs : ∀ᶠ g in 𝓝 (model c),∀ x∈Metric.closedBall (0:Plane) R,0<x.2→vel g x=0→a g=x := by
    apply (isCompact_closedBall (0:Plane) R).eventually_forall_of_forall_eventually
    intro x _
    by_cases hx : vel (model c) x=0
    · have hv := (evalu ..).trans hx
      rcases (station h.toSun hv).1.lt_or_gt with ht|ht
      · have hc : ContinuousAt (fun z : Coeff × Plane => z.2.2) (model c,x) := by fun_prop
        exact (hc.eventually_mem (Iio_mem_nhds ht)).mono fun _ hz hp _ => (hz.not_ge hp.le).elim
      have hm:=h.toSun.upper_eq h.pure h.upper h.zero ht hv
      subst x
      exact ha.unique.mono fun _ hz _ => hz
    have hc : ContinuousAt (fun z : Coeff × Plane => vel z.1 z.2) (model c,x) := by unfold vel hom;fun_prop
    exact (hc.eventually_ne hx).mono fun _ hz _ h' => (hz h').elim
  filter_upwards [hs,hR] with g hg hs he x hx hz
  exact (hg _ (hs hz) hx hz).symm.trans (hg _ (hs he) h.upper he)
theorem Still.alone_near (h:Still c m) (hu:Top c) :
    ∀ᶠ g in 𝓝 (model c), vel g m=0 → ∀G,(field g).PeriodicOrbit G→Surrounds G m := by
  filter_upwards [h.unique_near,h.toGood.all_near hu h.safe] with g he ht hz G hG
  obtain ⟨z,⟨h₀,_⟩,hs,_⟩:=periodic_orbit_mark hG
  obtain ⟨x,_,_,hx⟩ := launches hG hs
  have hv := ht _ hG (hx true)
  change 0<(launch z (x true)).2 at hv
  have hy:0<z.2:=by simpa [launch] using hv
  rw [field_eval] at h₀
  exact he hz _ hy h₀ ▸ hs

end Chambers.Ascend.Dune
