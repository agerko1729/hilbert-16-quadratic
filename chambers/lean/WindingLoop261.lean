import WheelCompare261
import Physical261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Limit Chambers.Lift
variable {f : Coeff} {K : Set Plane} {z : ℝ → Space}

theorem Guard.loop (h : Guard f K) (he : ∀ p ∈ K, vel f p ≠ 0) :
    ∃ G : Set Plane, (field f).PeriodicOrbit G ∧ G ⊆ K := by
  obtain ⟨z,hz,hw,hk⟩ := h.has_motion
  have hn : ¬Injective z := by
    intro hi
    obtain ⟨p,hp,ht⟩ := h.end_top hz.solution (hz.height_pos hw) hi hk
    obtain ⟨q,hq,rfl⟩ : p ∈ up '' rim K := (h.compact_rim.image continuous_up).isClosed.mem_of_tendsto ht
      (Eventually.of_forall fun t => ⟨_,hk t,up_affine (hz.mem t) (hz.height_pos hw t)⟩)
    exact he q hq.1 (by simpa using (finite_zero (up_pos q).ne' hp.2).2)
  have ha : ∃ a b : ℝ, a<b ∧ z b=z a := by
    by_contra! hd
    apply hn
    intro a b hab
    rcases lt_trichotomy a b with h'|h'|h'
    · exact (hd a b h' hab.symm).elim
    · exact h'
    exact (hd b a h' hab).elim
  obtain ⟨a,b,h₁,h₂⟩ := ha
  obtain ⟨T,hT⟩ := hz.first_period (sub_pos.mpr h₁) (by simpa using hz.period_of_hit h₂ 0)
  exact ⟨_,hT.projects,fun _ ⟨t,ht⟩ => ht ▸ (hk t).1⟩

theorem Winding.loop (h : Winding f z) (hf : (zeros f).Finite)
    (he : ∀ p ∈ shadow z, vel f p ≠ 0) :
    ∃ G : Set Plane, (field f).PeriodicOrbit G ∧ G ⊆ shadow z := by
  have hz : ∃ᶠ t : ℝ in atTop, z t ∈ disk := (Eventually.of_forall h.track.mem).frequently
  obtain ⟨q,_,hq⟩ := disk_compact.exists_mapClusterPt_of_frequently hz
  have ht : affine q ∈ shadow z := ⟨_,hq,rfl⟩
  exact (h.guard hf ht (he _ ht)).loop he

end Chambers.Wheel
