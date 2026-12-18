import CrowdTerminal261
/-! Periodic trajectories avoid a fixed neighborhood of
a hyperbolic nonsaddle uniformly in all nearby fields. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Limit
variable {f : Coeff} {p : Space}

theorem nonsaddle_avoided (hs : SimpleZeros f) (hi : ¬badInfinity f)
    (hp : p∈fixed f) (hw : ¬weak f p) (ha : ¬saddle f p) :
    ∀ᶠ w : Coeff × Space in 𝓝 (f,p), ¬∃z T,ClosedOrbit w.1 z T ∧ z 0=w.2 := by
  apply Filter.mem_iff_ultrafilter.mpr
  intro l hl
  apply Ultrafilter.eventually_not.mpr
  intro hh
  obtain ⟨z,hz⟩ := hh.choice
  obtain ⟨T,hT⟩ := hz.choice
  have hf : Tendsto Prod.fst (l:Filter (Coeff × Space)) (𝓝 f) := continuousAt_fst.tendsto.mono_left hl
  have hq : Tendsto Prod.snd (l:Filter (Coeff × Space)) (𝓝 p) := continuousAt_snd.tendsto.mono_left hl
  have hz := hT.mono fun _ h => h.1
  obtain ⟨x,hx,hx'⟩ := Solution.extract (hz.mono fun _ h => h.toTrajectory.solution) hf
  have h₀ : x 0=p := tendsto_nhds_unique (hx' 0) (hq.congr' (hT.mono fun _ h => h.2.symm))
  have he : compact f (x 0)=0 := h₀.symm ▸ hp.2
  by_cases hb : ∃D : ℝ,∀ᶠ n in (l:Filter (Coeff × Space)),T n≤D
  · obtain ⟨D,hD⟩ := hb
    have h := not_stationary_local (fun _=>h₀.symm ▸ simple_coordinates hs hi hp hw) hf hz hD hx hx'
    exact h.moving 0 he
  have ht : Tendsto T l atTop := by
    apply tendsto_atTop.2
    intro D
    exact (Ultrafilter.eventually_not.mpr (fun h=>hb ⟨D,h⟩)).mono fun _ hn=>(lt_of_not_ge hn).le
  have h := hx.const_of_zero he
  have hm : Tendsto x atTop (𝓝 p) := by rw [h,h₀];exact tendsto_const_nhds
  exact ha ((show limitOrbit l _ _ x from ⟨z,hz,hx'⟩).simple_saddle hs hi hf ht hx hp hm)

theorem quiet_center (hs : SimpleZeros f) (hi : ¬badInfinity f) (hz : vel f 0=0) (hd : 0<det f 0) (ht : tr f 0≠0) :
    ∃R> (0:ℝ), ∀ᶠ g in 𝓝 f,∀ G, (field g).PeriodicOrbit G → ∀p∈G,R≤‖p‖ := by
  let p := Lift.up 0
  have hp : p∈fixed f := by
    refine ⟨Lift.up_disk _,?_⟩
    have ha := congrArg Prod.fst hz
    have hb := congrArg Prod.snd hz
    simp [vel,hom] at ha hb
    simp [p,Lift.spec,compact,hom,radial,ha,hb]
  have hw : ¬weak f p := fun h=>ht (by simpa [p,Lift.affine_up] using h.2.2.2)
  have ha : ¬saddle f p := by
    rintro ⟨_,_,⟨_,he⟩|⟨he,_⟩⟩
    · exact hd.not_gt (by simpa [p,Lift.affine_up] using he)
    exact (show 0<p.2 by rw [show p=Lift.up 0 from rfl,Lift.height];exact inv_pos.mpr (Lift.speed_pos _)).ne' he
  have hh := nonsaddle_avoided hs hi hp hw ha
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hh
  obtain ⟨R,hR,hB⟩ := Metric.mem_nhds_iff.mp (Lift.continuous_up.continuousAt.preimage_mem_nhds hV)
  refine ⟨R,hR,?_⟩
  filter_upwards [hU] with g hg G hG u hu
  by_contra! he
  have hv : Lift.up u∈V := hB (by simpa [Metric.mem_ball] using he)
  obtain ⟨z,T,hz,hh⟩ := Lift.of_periodic hG
  obtain ⟨t,ht⟩ := hh.symm.subset (mem_image_of_mem _ hu)
  exact hUV (a:=(g,Lift.up u)) ⟨hg,hv⟩ ⟨_,_,hz.shift t,by simpa using ht⟩
end Chambers.Limit
