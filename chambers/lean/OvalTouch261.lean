import ForcedRay261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Tests
open FourCycles (launch)
variable {f : Coeff} {a : Plane} {G : Set Plane} {x : ℝ}
theorem near_ray (h₁ : ¬badFinite f) (h₂ : ¬badInfinity f) (h₃ : ¬circuit f)
    (huniq : ∀ H, (field f).PeriodicOrbit H → G=H)
    (hg : (field f).PeriodicOrbit G) (hx : launch a x ∈ G)
    (hv : ((field f).eval (launch a x)).2 ≠ 0) {V : Set ℝ} (hV : V ∈ 𝓝 x) :
    ∀ᶠ g in 𝓝 f, ∀ H, (field g).PeriodicOrbit H →
      ∃ r ∈ V, launch a r ∈ H := by
  have h (W : Set Plane) (hW : W∈𝓝 (launch a x)) :
      ∀ᶠ g in 𝓝 f, ∀ H,(field g).PeriodicOrbit H → (H ∩ W).Nonempty := by
    have hs : ∀ z T, ClosedOrbit f z T → ∃ t, affine ⁻¹' W ∈ 𝓝 (z t) := by
      intro z T hz
      rw [huniq _ hz.projects] at hx
      obtain ⟨t,ht⟩ := hx
      exact ⟨t,(Ridge.affine_cont (hz.interior t)).preimage_mem_nhds
        ((show affine (z t)=launch a x from ht).symm ▸ hW)⟩
    filter_upwards [Limit.capture h₁ h₂ h₃ hs] with g hg H hH
    obtain ⟨z,T,hz,hr⟩ := Lift.of_periodic hH
    obtain ⟨t,ht⟩ := hg z T hz
    exact ⟨affine (z t),Wheel.lift_eq hr ▸ mem_range_self t,ht⟩
  let B : FourCycles.Retention.Chart := ⟨launch a x,(0,-1),by simp⟩
  have hp (y : ℝ) : B.point y=launch a (x+y) := by
    simp [B,FourCycles.Retention.Chart.point,FourCycles.Retention.Chart.dir,launch,add_assoc]
  have hn : FourCycles.wedge ((field f).eval (B.point 0)) B.dir ≠ 0 := by
    simpa [B,FourCycles.wedge,FourCycles.Retention.Chart.dir] using hv
  have cv : Tendsto (fun r : ℝ => x+r) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun r : ℝ => x+r) by fun_prop).tendsto 0
  obtain ⟨l,u,hu,hu'⟩ := mem_nhds_iff_exists_Ioo_subset.mp (cv hV)
  obtain ⟨z,hz,_,⟨T,hT,hper⟩,rfl⟩ := hg
  obtain ⟨s,hs⟩ := hx
  have hr : z (T+s)=B.point 0 := by rw [add_comm,hper,hs,hp,add_zero]
  have hc := Capture.joint_cross (c:=FourCycles.Flow.coefficients (field f)) hT
    (fun t _ => hz.shift s t) hr hu hn
  obtain ⟨U,hU,W,hW,hUW⟩ := mem_nhds_prod_iff.mp hc
  rw [zero_add,hs] at hW
  have ct : Continuous (fun g => FourCycles.Flow.coefficients (field g)) := by
    apply continuous_pi
    intro i;fin_cases i <;> simp [field,FourCycles.Flow.coefficients] <;> constructor <;> fun_prop
  filter_upwards [ct.continuousAt.preimage_mem_nhds hU,h W hW] with g hg h' H hH
  obtain ⟨q,hq,hq'⟩ := h' H hH
  obtain ⟨_,hw,y,hy,rfl⟩ := hUW (show (FourCycles.Flow.coefficients (field g),q) ∈ U ×ˢ W from ⟨hg,hq'⟩) H hH hq
  exact ⟨x+y,hu' hy,hp y ▸ hw⟩

end Chambers.Tests
