import ClosedEvents261
import NestChange261
import Height261
import WheelNest261

/-! Nearby orbits forced around a fixed equilibrium.
    If the whole field has only one periodic image and no other
    events, an orbit must meet any prescribed neighborhood on it. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Tests
variable {f : Coeff} {m v : Plane} {G : Set Plane}

def Forced (f : Coeff) (m : Plane) := ∀ᶠ g in 𝓝 f, vel g m=0 →
  ∃ K, (field g).PeriodicOrbit K ∧ FourCycles.Surrounds K m

def Touches (f : Coeff) (m v : Plane) := ∀ W ∈ 𝓝 v, ∀ᶠ g in 𝓝 f, vel g m=0 →
  ∃ K, (field g).PeriodicOrbit K ∧ FourCycles.Surrounds K m ∧ (K ∩ W).Nonempty

def Robust (f : Coeff) (m : Plane) := ∀ G, (field f).PeriodicOrbit G →
  FourCycles.Surrounds G m → (∀ H, (field f).PeriodicOrbit H → FourCycles.Surrounds H m → G=H) →
  ∀ v ∈ G, Touches f m v

theorem Forced.touches (h : Forced f m) (ha : ¬badFinite f) (hb : ¬badInfinity f)
    (hc : ¬circuit f) (hu : ∀ H, (field f).PeriodicOrbit H → G=H)
    (hv : v ∈ G) : Touches f m v := by
  intro W hW
  have hs : ∀ z T, ClosedOrbit f z T → ∃ t, affine ⁻¹' W ∈ 𝓝 (z t) := by
    intro z T hz
    rw [hu _ hz.projects] at hv
    obtain ⟨t,ht⟩ := hv
    refine ⟨t,(Ridge.affine_cont (hz.interior t)).preimage_mem_nhds ?_⟩
    exact (show affine (z t)=v from ht).symm ▸ hW
  filter_upwards [h,Limit.capture ha hb hc hs] with g hg hg' he
  obtain ⟨K,hK,hm⟩ := hg he
  obtain ⟨z,T,hz,hr⟩ := Lift.of_periodic hK
  obtain ⟨t,ht⟩ := hg' z T hz
  exact ⟨K,hK,hm,affine (z t),Wheel.lift_eq hr ▸ mem_range_self t,ht⟩

theorem Forced.robust (h : Forced f m) (ha : ¬badFinite f) (hb : ¬badInfinity f)
    (hc : ¬circuit f) (hm : ∀ H, (field f).PeriodicOrbit H → FourCycles.Surrounds H m) :
    Robust f m := by
  intro G _ _ hu v hv
  exact h.touches ha hb hc (fun H hH => hu _ hH (hm H hH)) hv

end Chambers.Tests
