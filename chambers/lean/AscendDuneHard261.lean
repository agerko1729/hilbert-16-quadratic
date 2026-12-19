import AscendDuneWarm261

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

theorem Good.finite (h : Good c) (hy : 0<m.2) (he : c.field.eval m=0)
    (ht : c.field.trace m≠0) : ¬badFinite (model c) := by
  rintro ⟨x,hx,hd|⟨_,hd⟩⟩
  · exact (h.pure x hx).ne' hd
  rw [←Ascend.trace] at hd
  rw [←evalu] at hx
  rcases (station h.toSun hx).1.lt_or_gt with hz|hz
  · exact (h.back hx hz).ne hd
  exact ht (h.toSun.upper_eq h.pure hy he hz hx ▸ hd)

def LowerHard (c : Params) := ∀⦃G : Orbit⦄ ⦃z : Plane⦄,c.field.PeriodicOrbit G →
  c.field.eval z=0→z.2<0→Surrounds G z→c.field.hyperbolic G
def Hard (c : Params) (m : Plane) := ∀⦃t⦄,Cross c m t→deriv (Δ c m) t≠0
theorem Hard.front {G : Orbit} (h : Hard c m) (hy : 0<m.2) (hz : c.field.eval m=0)
    (hg : c.field.PeriodicOrbit G) (hs : Surrounds G m) : c.field.hyperbolic G := by
  obtain ⟨u,_,hu,he⟩ := launches hg hs
  have hr := disk_return hg hs hz (horiz c) hu (he true) _ ⟨hu,le_rfl⟩
  have hv := periodic_fixed hg hs hz (horiz c) hu (he true)
  have hne := h ⟨hz,hy,hr,hv⟩
  rw [Duets.D,delta_eq hr hz,sub_ne_zero] at hne
  obtain ⟨Γ,hΓ,hP⟩ := hr.orbit hz hv
  have hmem : launch m (u true)∈Γ∩markRay m := hΓ.symm ▸ mem_singleton _
  rw [hg.eq_of_mem hP.periodic (he true) hmem.1]
  exact ⟨_,_,hP,hne⟩

theorem Good.hard (h : Good c) (hy : 0<m.2) (hz : c.field.eval m=0)
    (hg : Hard c m) (hl : LowerHard c) : ¬neutral (model c) := by
  apply Capture.nonneutral_of_hyperbolic
  simp only [model_field]
  intro G hG
  obtain ⟨z,he,hs⟩ := Basin.encloses hG
  rcases (station h.toSun he).1.lt_or_gt with hv|hv
  · exact hl hG he hv hs
  exact hg.front hy hz hG (h.toSun.upper_eq h.pure hy hz hv he ▸ hs)

theorem Good.regular (h : Good c) (hy : 0<m.2) (hz : c.field.eval m=0)
    (ht : c.field.trace m≠0) (hc : ¬circuit (model c))
    (hg : Hard c m) (hl : LowerHard c) : model c∈U :=
  (regular_iff _).mpr (not_or.mpr ⟨h.finite hy hz ht,not_or.mpr ⟨h.toSun.infinity,not_or.mpr ⟨h.hard hy hz hg hl,hc⟩⟩⟩)

theorem Good.simple (h : Good c) (he : c.α=0) (hc : ¬circuit (model c))
    (hg : Hard c (vertex c)) (hl : LowerHard c) : Hopf.SimpleMark (model c) (vertex c) := by
  have hf := h.rest he
  have hz := (evalu ..).symm.trans hf.zero
  refine ⟨hz,h.pure _ hz,(trace ..).symm.trans hf.weak,fun _ hh=>(h.pure _ hh).ne',h.toSun.infinity,hc,
     h.hard (m:=vertex c) h.pos hf.zero hg hl,?_⟩
  intro z hh _ ht
  rw [←evalu] at hh
  rw [←Ascend.trace] at ht
  rcases (station h.toSun hh).1.lt_or_gt with hy|hy
  · exact ((h.back hh hy).ne ht).elim
  exact h.toSun.upper_eq h.pure (m:=vertex c) h.pos hf.zero hy hh

end Chambers.Ascend.Dune
