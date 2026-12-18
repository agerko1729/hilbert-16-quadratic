import SecEndpoint261
import Interior261

/-! No endpoint at infinity for a limit of periodic images
    with divergent periods and nonpositive leading degree. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Limit
variable {ι : Type*} {l : Ultrafilter ι} {f : Coeff} {F : ι → Coeff}
  {T : ι → ℝ} {x : ℝ → Space} {p q : Space}

theorem limitOrbit.reverse (h : limitOrbit l F T x) :
    limitOrbit l (fun n => -F n) T (fun t => x (-t)) := by
  obtain ⟨z,hz,hc⟩ := h
  exact ⟨fun n t => z n (-t),hz.mono fun _ k => reverse_orbit k,fun t => hc (-t)⟩

theorem predecessor (h₁ : ¬badFinite f) (h₂ : ¬badInfinity f)
    (hf : Tendsto F l (𝓝 f)) (ht : Tendsto T l atTop)
    (hx : limitOrbit l F T x) (hp : p ∈ fixed f) (he : Tendsto x atBot (𝓝 p)) :
    ∃ y, limitOrbit l F T y ∧ Trajectory f y ∧ Tendsto y atTop (𝓝 p) := by
  have hfin : ¬badFinite (-f) := by
    intro e
    exact h₁ (by simpa using scale_badFinite (by norm_num : (-1:ℝ)≠0) e)
  have hz : p∈fixed (-f) := by
    refine ⟨hp.1,?_⟩
    simpa [hp.2] using smul_compact (-1:ℝ) f p
  obtain ⟨u,hu,hu',hu''⟩ := successor hfin (Node.neg_infinity h₂) hf.neg ht hx.reverse hz
    (he.comp tendsto_neg_atTop_atBot)
  refine ⟨fun t => u (-t),?_,?_,hu''.comp tendsto_neg_atTop_atBot⟩
  · simpa only [neg_neg] using hu.reverse
  simpa only [neg_neg] using Wheel.reverseTrack hu'

theorem arc_height (hi : ¬badInfinity f) (hl : leadingTag f≠2) (h : Arc f p q x)
    (hp : saddle f p) (hq : saddle f q) (t : ℝ) : (x t).2≠0 := by
  intro he
  apply Equator.excludes hi hl h hp hq
  intro s
  have hh := h.orbit.height t s
  rw [he,zero_mul] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_right (Real.exp_ne_zero _)

theorem limitOrbit.end_finite (hx : limitOrbit l F T x) (h₁ : ¬badFinite f) (h₂ : ¬badInfinity f)
    (hl : leadingTag f≠2) (hf : Tendsto F l (𝓝 f)) (ht : Tendsto T l atTop)
    (hp : p∈fixed f) (he : Tendsto x atTop (𝓝 p)) : 0<p.2 := by
  rcases hp.1.2.eq_or_lt with heq|hpos
  swap; exact hpos
  have hfin := finite_fixed h₁ h₂
  obtain ⟨v,hv,hv',hv''⟩ := successor h₁ h₂ hf ht hx hp he
  obtain ⟨u,hu,hu',hu''⟩ := predecessor h₁ h₂ hf ht hv hp hv''
  obtain ⟨a,ha,ha'⟩ := (hu.ends hf ht hfin).1
  obtain ⟨b,hb,hb'⟩ := (hv.ends hf ht hfin).2
  obtain ⟨w,hw,hw',hw''⟩ := predecessor h₁ h₂ hf ht hu ha ha'
  have hsa := hw.end_saddle h₁ h₂ hf ht hw'.solution ha hw''
  have hsp := hu.end_saddle h₁ h₂ hf ht hu'.solution hp hu''
  have hsb := hv.end_saddle h₁ h₂ hf ht hv'.solution hb hb'
  have hleft := arc_height h₂ hl ⟨hu',ha',hu''⟩ hsa hsp
  have hright := arc_height h₂ hl ⟨hv',hv'',hb'⟩ hsp hsb
  have hc : Continuous (fun z => -radial f z) := by unfold radial hom;fun_prop
  have hd (z : ℝ→Space) (hz : Trajectory f z) (t : ℝ) :
      HasDerivAt (Prod.snd ∘ z) (-radial f (z t)*(z t).2) t :=
    (hz.W t).congr_deriv (by unfold compact;ring)
  have hA := continuous_snd.continuousAt.tendsto.comp hu''
  have hB := continuous_snd.continuousAt.tendsto.comp hv''
  rw [←heq] at hA hB
  have lo := Barrier.goes_left (hd v hv') hB (hc.continuousAt.tendsto.comp hv'') hright
  have hi := Barrier.goes_right (hd u hu') hA (hc.continuousAt.tendsto.comp hu'') hleft
  have hm := hsp.2.2.resolve_left (fun h => h.1.ne heq)
  exact ((right_ne_zero_of_mul hm.2.ne') (neg_eq_zero.mp (le_antisymm hi lo))).elim

end Chambers.Limit
