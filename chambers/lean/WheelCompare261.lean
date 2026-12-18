import WheelCycle261
import WheelSaddle261
import WheelSource261
import WheelEvents261
import ClosedEvents261

/-!
# Dynamical inward comparison

A guard for the later field traps a trajectory of the earlier
one. Its compact limit set avoids the source. If all limit points
are stationary, their finiteness gives convergence to a common
saddle, which the incoming-ray comparison excludes. Otherwise
the limit set supplies a guard for the earlier field, hence
recurrence there.
-/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine Lift Limit
variable {f g : Coeff} {K : Set Plane} {z : ℝ → Space}

theorem Winding.stationary (h : Winding f z) (hf : f ∈ U) (hn : NoOrbit f) :
    ∃ p ∈ shadow z, vel f p = 0 ∧ Tendsto (affine ∘ z) atTop (𝓝 p) := by
  have hfin := Zeros.finite (regular_of_mem hf) (simple_of_mem hf)
  have hs : shadow z ⊆ zeros f := by
    intro p hp
    by_contra he
    exact (h.guard hfin hp he).impossible hn hf
  have hω : omega z ⊆ up '' zeros f := by
    intro q hq
    exact ⟨_,hs ⟨_,hq,rfl⟩,up_affine (in_disk h.track.solution hq) (h.inside _ hq)⟩
  obtain ⟨q,hq,hm,ht⟩ := end_eq h.track.solution
    (finite_collapse h.track.solution ((hfin.image up).subset hω))
  have hq' : q ∈ omega z := ht.mapClusterPt
  have hp : affine q ∈ shadow z := ⟨q,hq',rfl⟩
  exact ⟨_,hp,hs hp,(chart_cont (h.inside _ hq')).tendsto.comp ht⟩

theorem Guard.excluded (h : Guard g K) (hf : Rotor f) (hu : f ∈ U) (hn : NoOrbit f)
    (hd : 0 < det f 0) (ht : 0 < tr f 0) (hin : Inward f g)
    (he : zeros g = zeros f) (hsad : ∀ p ∈ rim K, vel g p = 0 → det g p < 0) : False := by
  obtain ⟨z,hz,hsub,hpath⟩ := h.winds hf ⟨hf.base,hd,ht⟩ hin he.subset
  obtain ⟨p,hp,hv,hlim⟩ := hz.stationary hu hn
  have hp' : p ≠ 0 := fun he => hz.outside (he ▸ hp)
  have hv' : vel g p = 0 := he.symm.subset hv
  have hr := (h.closure_cases (hsub hp)).resolve_left fun hi => spin_move (h.positive hi hp') hv'
  let B : Face := ⟨p,hp'⟩
  have hfin : (zeros g).Finite := by rw [he]; exact Zeros.finite (regular_of_mem hu) (simple_of_mem hu)
  exact B.no_saddle_end h hf hin hfin hv' (hsad p hr hv') hr hz.track hz.height hpath hlim

theorem turn (hf : f ∈ U) (hn : NoOrbit f) (hi : ¬badInfinity g)
    (h₀ : Node.Source f 0) (h₁ : Node.Source g 0) (hr : Rotor f) (hr' : Rotor g)
    (he : zeros g = zeros f) (hw : Inward f g) : g ∈ U ∧ NoOrbit g := by
  have hx (K : Set Plane) (h : Guard g K) : False :=
    h.excluded hr hf hn h₀.2.1 h₀.2.2.1 hw he (fun p hp hv => h₁.2.2.2 p hv (h.nonzero hp.1))
  have hc : ¬ circuit g := by
    intro ht
    obtain ⟨K,hK⟩ := circuit_guard ht hr' h₁ hi
    exact hx K hK
  have ho : NoOrbit g := by
    intro z T hz
    obtain ⟨K,hK⟩ := cycle_guard hz hr' h₁
    exact hx K hK
  refine ⟨(regular_iff g).mpr ?_,ho⟩
  rintro (h|h|⟨z,T,h,_⟩|h)
  · exact h₁.goodFinite h
  · exact hi h
  · exact ho _ _ h
  · exact hc h

end Chambers.Wheel
