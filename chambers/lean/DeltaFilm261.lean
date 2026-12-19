import DeltaCape261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Jetty.Triangle
variable {v w:Space} {x y l u s b K:ℝ}
open FourCycles (Params)
open ChamberPressure (Branch)
variable {p:Params} {σ:ℝ}
structure Film (p:Params) (l u:ℝ) where
  path:Branch
  flow:path.Curve p l u
  start:Tendsto path.X (𝓝[Ioo l u] l) (𝓝 0)
  stop:Tendsto path.X (𝓝[Ioo l u] u) (𝓝 0)
namespace Film
variable (f:Film p l u)
def pathX:= (Ioo l u).indicator f.path.X
theorem none (hy:y∉Ioo l u):f.pathX y=0:=indicator_of_notMem hy _
theorem same (hy:y∈Ioo l u):f.pathX y=f.path.X y:=indicator_of_mem hy _
theorem move (hy:y∈Ioo l u):HasDerivAt f.pathX (f.path.speedD p y) y:=
  (f.flow.motion y hy).curve.congr_of_eventuallyEq
    ((isOpen_Ioo.eventually_mem hy).mono (fun _ hv=>f.same hv))
theorem ends (hy:y∉Ioo l u) (he:Tendsto f.path.X (𝓝[Ioo l u] y) (𝓝 0)):ContinuousAt f.pathX y:=by
  have hv:ContinuousWithinAt f.pathX (Ioo l u) y:=by
    rw [ContinuousWithinAt,f.none hy]
    exact he.congr' (eventually_mem_nhdsWithin.mono (fun _ ht=>(f.same ht).symm))
  have hw:ContinuousWithinAt f.pathX (Ioo l u)ᶜ y:=by
    rw [ContinuousWithinAt,f.none hy]
    exact tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono (fun _ ht=>(f.none ht).symm))
  simpa [ContinuousWithinAt,ContinuousAt] using hv.union hw
theorem smooth (hy:y∈Icc l u):ContinuousAt f.pathX y:=by
  rcases eq_or_lt_of_le hy.1 with rfl|h₁
  · exact f.ends (by simp) f.start
  rcases eq_or_lt_of_le hy.2 with rfl|h₂
  · exact f.ends (by simp) f.stop
  exact (f.move ⟨h₁,h₂⟩).continuousAt
end Film
end Chambers.Jetty.Triangle