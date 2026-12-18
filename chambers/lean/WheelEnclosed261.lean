import WheelSeparate261
import WheelAnnular261
import Sections261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f : Coeff} {K G : Set Plane}

theorem Guard.ring (h : Guard f K) : Guard f (rim K) := by
  refine ⟨h.toRotor,h.compact_rim,fun he => h.outside he.1,fun _ he hm => h.rim_through he hm,?_⟩
  intro v hv
  obtain ⟨r,hr,he⟩ := h.point hv
  exact ⟨r,hr,he,h.moving he⟩

theorem Guard.knot (h : Guard f K) (hk : Separate f K) : ∃ r ∈ rim K, vel f r=0 := by
  by_contra! hn
  obtain ⟨G,hG,hi⟩ := h.ring.loop hn
  have hv := Set.disjoint_left.mp (hk G hG)
  obtain ⟨z,_,_,_,rfl⟩ := hG
  exact hv (hi (mem_range_self 0)).1 (mem_range_self 0)

theorem Guard.enclosed (h : Guard f K) (hk : Separate f K) (hd : 0<det f 0)
    (hg : (field f).PeriodicOrbit G) (hm : FourCycles.Surrounds G 0) : G ⊆ inner K := by
  obtain ⟨q,hq,he⟩ := h.knot hk
  have H := periodic_guard h.toRotor hd hg hm
  have hn := h.nonzero hq.1
  obtain ⟨r,hr,ha⟩ := H.point hn
  have ht : r < 1 := by
    by_contra! hu
    rcases hu.eq_or_lt with he|he'
    · rw [←he,one_smul] at ha
      exact Set.disjoint_left.mp (hk G hg) hq.1 ha.1
    have hp := rim_inner ha ⟨(inv_pos.mpr hr).le,inv_lt_one_of_one_lt₀ he'⟩
    rw [inv_smul_smul₀ hr.ne'] at hp
    exact spin_move (H.positive hp hn) he
  apply IsPreconnected.subset_left_of_subset_union (inner_open h.finiteSize.isClosed)
    isClosed_closure.isOpen_compl
    (Set.disjoint_left.mpr (fun _ hx he => he (subset_closure hx))) _ ⟨_,ha.1,rim_inner hq ⟨hr.le,ht⟩⟩
  · obtain ⟨z,T,hz,he⟩ := Lift.of_periodic hg
    rw [←lift_eq he]
    exact isPreconnected_range (affine_cont hz.toTrajectory (hz.interior 0))
  intro x hx
  by_cases hu : x ∈ closure (inner K)
  · exact .inl ((h.closure_cases hu).resolve_right fun he => Set.disjoint_left.mp (hk G hg) he.1 hx)
  exact .inr hu

def noPair (f : Coeff) : Prop :=
  {G | (field f).PeriodicOrbit G ∧ FourCycles.Surrounds G 0}.Subsingleton

theorem Guard.contradiction (h : Guard f K) (ht : tr f 0 ≤ 0)
    (he : ∀ᶠ d in 𝓝[>] (0:ℝ), noPair (bias f (-d)) ∧ (zeros (bias f (-d))).Finite ∧
      0<det (bias f (-d)) 0 ∧ 0<det (bias f (-2*d)) 0)
    (hn : ∃ᶠ d in 𝓝[>] (0:ℝ), ∃ G, (field (bias f (-2*d))).PeriodicOrbit G ∧ G ⊆ inner K) :
    False := by
  obtain ⟨d,⟨G,hG,hs⟩,⟨hh,hf,hd,hd'⟩,hp⟩ := (hn.and_eventually (he.and self_mem_nhdsWithin)).exists
  change 0<d at hp
  have hm := (h.strict_inner (by linarith : -2*d ≠ 0) hG (hs.trans subset_closure)).2
  have hb := periodic_guard (h.toRotor.biased _) hd' hG hm
  obtain ⟨I,J,hI,h₁,hJ,h₂,hu⟩ := h.two_bias hp hb hs hf (by rw [bias_tr]; linarith) hd
  exact hu (hh ⟨hI,h₁⟩ ⟨hJ,h₂⟩)

end Chambers.Wheel
