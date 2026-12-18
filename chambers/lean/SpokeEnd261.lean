import SecEndpoint261
import SimpleLimit261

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

theorem limitOrbit.simple_saddle (hx : limitOrbit l F T x) (h₁ : SimpleZeros f) (h₂ : ¬badInfinity f)
    (hf : Tendsto F l (𝓝 f)) (ht : Tendsto T l atTop) (hx' : Solution f x)
    (hp : p∈fixed f) (he : Tendsto x atTop (𝓝 p)) : saddle f p := by
  obtain ⟨C⟩ := simple_coordinates h₁ h₂ hp (fun hw => long_nonfocal hf ht hx he hw.focus)
  obtain ⟨y,_,hy,hy'⟩ := successor_local (simple_finite_fixed h₁ h₂) C hf ht hx he
  by_cases hn : compact f (x 0) ≠ 0
  · exact Local.saddle_of_both C hp.2 (hx'.trajectory hn) hy he hy'
  have hconst := hx'.const_of_zero (not_ne_iff.mp hn)
  have hrev : limitOrbit l (fun i => -F i) T x := by
    obtain ⟨z,hz,hh⟩ := hx
    refine ⟨fun i t => z i (-t),hz.mono fun _ h => reverse_orbit h,fun t => ?_⟩
    have hv : x (-t)=x t := (congrFun hconst (-t)).trans (congrFun hconst t).symm
    rw [←hv];exact hh (-t)
  have hfin : SimpleZeros (-f) := by
    rw [←neg_one_smul ℝ f]
    intro m hv
    rw [vel,smul_hom,smul_eq_zero] at hv
    rw [smul_det]
    exact mul_ne_zero (by norm_num) (h₁ _ (hv.resolve_left (by norm_num)))
  have hz : p∈fixed (-f) := by
    refine ⟨hp.1,?_⟩
    simpa [hp.2] using smul_compact (-1:ℝ) f p
  have hneg := Node.neg_infinity h₂
  obtain ⟨D⟩ := simple_coordinates hfin hneg hz (fun hw => long_nonfocal hf.neg ht hrev he hw.focus)
  obtain ⟨u,_,hu,hu'⟩ := successor_local (simple_finite_fixed hfin hneg) D hf.neg ht hrev he
  have hv : Trajectory f (fun t => u (-t)) := by simpa only [neg_neg] using Wheel.reverseTrack hu
  exact Local.saddle_of_both C hp.2 hv hy (hu'.comp tendsto_neg_atTop_atBot) hy'

end Chambers.Limit
