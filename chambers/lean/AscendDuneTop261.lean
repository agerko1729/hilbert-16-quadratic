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

def Top (c : Params) := ∀⦃G : Orbit⦄,c.field.PeriodicOrbit G→G⊆upperHalfPlane
theorem Top.only (h : Top c) (hu : Good c) (hy : 0<m.2) (he : c.field.eval m=0) :
    c.field.cycles=c.field.nest m := by
  apply Set.Subset.antisymm _ fun _ hh=>hh.1
  intro G hG
  obtain ⟨z,hz,hs⟩ := Basin.encloses hG.1
  obtain ⟨x,_,_,hx⟩ := launches hG.1 hs
  have ht : 0<z.2 := by
    have hv := h hG.1 (hx true)
    change 0<(launch z (x true)).2 at hv
    simpa [launch] using hv
  exact ⟨hG,he,hu.toSun.upper_eq hu.pure hy he ht hz ▸ hs⟩

theorem Top.lower (h : Top c) : LowerHard c := by
  intro G z hg _ hn hs
  obtain ⟨x,_,_,hx⟩ := launches hg hs
  have hv := h hg (hx true)
  change 0<(launch z (x true)).2 at hv
  exact (hn.not_gt (by simpa [launch] using hv)).elim

theorem Good.top (h : Good c) (hy : 0<m.2) (he : c.field.cycles=c.field.nest m) : Top c := by
  intro G hG
  obtain ⟨z,hz,hs⟩ := Basin.encloses hG
  rcases (station h.toSun hz).1.lt_or_gt with hv|hv
  · have ha := strong_orbit hG hz (horiz c) (h.back hz hv).ne hs
    have hh := he.subset ha.1
    exact upper_orbit hG hh.2.2 hh.2.1 hy
  exact upper_orbit hG hs hz hv

theorem Good.high (h : Good c) (he : vel (model c) m=0) (ht : tr (model c) m=0) : 0<m.2 := by
  rw [←evalu] at he
  rcases (station h.toSun he).1.lt_or_gt with hv|hv
  · exact ((h.back he hv).ne ((trace ..).trans ht)).elim
  exact hv

theorem Good.top_near (h : Good (param v)) (he : Top (param v)) (hc : ¬circuit (model (param v))) :
    ∀ᶠ w in 𝓝 v,Top (param w) := by
  apply Filter.mem_iff_ultrafilter.mpr
  intro l hl
  by_contra hn
  have hb := Ultrafilter.eventually_not.mpr hn
  have ha : ∀ᶠw in (l : Filter Shelf.Site), ∃z : Plane,z.2≤0 ∧
      ∃G,(field (model (param w))).PeriodicOrbit G ∧ z∈G ∧ Lift.up '' G⊆univ := by
    filter_upwards [hb] with w hw
    change ¬∀G,(param w).field.PeriodicOrbit G→∀z∈G,0<z.2 at hw
    push Not at hw
    obtain ⟨G,hG,z,hz,ht⟩ := hw
    exact ⟨z,ht,G,hG,hz,subset_univ _⟩
  obtain ⟨r,hr⟩ := ha.choice
  obtain ⟨z,hz,hh⟩ := Limit.periodic_within isClosed_univ ((Shelf.works h.left).tendsto.mono_left hl)
    (fun _ he=>(h.pure _ he).ne') h.toSun.infinity (by rintro ⟨N,_⟩;exact hc (Duets.real_circuit N))
    (hr.mono fun _ hw=>hw.2)
  have ht := le_of_tendsto hz.snd_nhds (hr.mono fun _ hw=>hw.1)
  rcases hh with hh|⟨G,hG,hz⟩
  · exact ht.not_gt (h.high hh.1 hh.2)
  rw [model_field] at hG
  exact ht.not_gt (he hG hz)

end Chambers.Ascend.Dune
