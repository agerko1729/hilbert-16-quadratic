import SecLiftPair261

/-! Any limiting forward endpoint of closed orbits with
diverging periods must be a saddle. If the limiting
trajectory is constant, obtain the incoming trajectory
by reversing the approximants and using the exit lemma. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Limit
variable {ι : Type*} {l : Ultrafilter ι} {f : Coeff} {F : ι → Coeff}
  {T : ι → ℝ} {z : ι → ℝ → Space} {x : ℝ → Space} {p : Space}

theorem reverse_orbit {T : ℝ} (hx : ClosedOrbit f x T) : ClosedOrbit (-f) (fun t => x (-t)) T := by
  refine ⟨Wheel.reverseTrack hx.toTrajectory,hx.pos,?_,?_⟩
  · intro t
    simpa only [show -(t+T)+T= -t by ring] using (hx.periodic (-(t+T))).symm
  intro a ha b hb he
  rcases lt_trichotomy a b with h|h|h
  · exact ((hx.distinct (a:= -b) (b:= -a) (neg_lt_neg h) (by linarith [ha.1,hb.2])) he.symm).elim
  · exact h
  exact ((hx.distinct (a:= -a) (b:= -b) (neg_lt_neg h) (by linarith [ha.2,hb.1])) he).elim

theorem limitOrbit.end_saddle (hx : limitOrbit l F T x) (h₁ : ¬badFinite f) (h₂ : ¬badInfinity f)
    (hf : Tendsto F l (𝓝 f)) (ht : Tendsto T l atTop) (hx' : Solution f x)
    (hp : p∈fixed f) (he : Tendsto x atTop (𝓝 p)) : saddle f p := by
  obtain ⟨y,_,hy,hy'⟩ := successor h₁ h₂ hf ht hx hp he
  obtain ⟨C⟩ := Local.coordinates h₁ h₂ hp
  by_cases hn : compact f (x 0) ≠ 0
  · exact Local.saddle_of_both C hp.2 (hx'.trajectory hn) hy he hy'
  have hconst := hx'.const_of_zero (not_ne_iff.mp hn)
  have hrev : limitOrbit l (fun i => -F i) T x := by
    obtain ⟨z,hz,hh⟩ := hx
    refine ⟨fun i t => z i (-t),hz.mono fun _ h => reverse_orbit h,fun t => ?_⟩
    have hv : x (-t)=x t := (congrFun hconst (-t)).trans (congrFun hconst t).symm
    rw [←hv];exact hh (-t)
  have hfin : ¬badFinite (-f) := by
    intro e
    exact h₁ (by simpa using scale_badFinite (by norm_num : (-1:ℝ)≠0) e)
  have hz : p∈fixed (-f) := by
    refine ⟨hp.1,?_⟩
    simpa [hp.2] using smul_compact (-1:ℝ) f p
  obtain ⟨u,_,hu,hu'⟩ := successor hfin (Node.neg_infinity h₂) hf.neg ht hrev hz he
  have hv : Trajectory f (fun t => u (-t)) := by simpa only [neg_neg] using Wheel.reverseTrack hu
  exact Local.saddle_of_both C hp.2 hv hy (hu'.comp tendsto_neg_atTop_atBot) hy'

end Chambers.Limit
