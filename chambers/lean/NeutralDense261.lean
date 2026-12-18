import NeutralCountable261
import ClosedEvents261
import AffineZeros261
import RootBranch261

/-! In a strong circuit-free neighborhood the unfolding
avoids the whole discriminant while keeping the leading
quadratic pair fixed. Translation returns the mark to zero. -/
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Chambers.Unfold
open Chambers.Affine
variable {f : Coeff}

def same (f g : Coeff) := ∀ p, hom f p 0=hom g p 0

def drift (f : Coeff) (t : ℝ) : Coeff :=
  ![f 0-t*(f 4+2*f 11),f 1,f 2,f 3,f 4,f 5,f 6+t*(2*f 3+f 10),f 7,f 8,f 9,f 10,f 11]

theorem drift_zero (f : Coeff) : drift f 0=f := by ext i;fin_cases i <;> simp [drift]
theorem drift_same (f : Coeff) (t : ℝ) : same (drift f t) f := by intro p;simp [hom,drift]
theorem drift_limit (f : Coeff) : Tendsto (drift f) (𝓝 0) (𝓝 f) := by
  have hc : Continuous (drift f) := by
    apply continuous_pi;intro i;fin_cases i <;> simp [drift] <;> fun_prop
  simpa [drift_zero] using hc.tendsto 0

open FourCycles.Retention in
theorem drift_eq (f : Coeff) (t : ℝ) : field (drift f t)=driftField (field f) t := by
  simp [field,drift,driftField,perturb,Affine.perturb,vx,vy,divergence,Affine.scale,Affine.add,Affine.const]
  ring

theorem countable (ht : ∃ p, tr f p≠0) : {t | neutral (drift f t)}.Countable := by
  have he : ∃ p, (field f).trace p≠0 := by simpa only [field_trace] using ht
  apply (FourCycles.Retention.drift_countable he).mono
  intro t hn
  change neutral (drift f t) at hn
  rw [Return.neutral_iff_return] at hn
  obtain ⟨G,_,_,h,hd⟩ := hn
  change ∃ G, (FourCycles.Retention.driftField (field f) t).PeriodicOrbit G ∧
    ¬(FourCycles.Retention.driftField (field f) t).hyperbolic G
  rw [←drift_eq]
  exact ⟨G,h.periodic,fun ⟨_,_,h',hn⟩ => hn ((h'.deriv_eq h).trans hd)⟩

theorem often (ht : ∃ p, tr f p≠0) : ∃ᶠ t in 𝓝 (0:ℝ), ¬neutral (drift f t) := by
  have he : ∀ᵐ t ∂(volume : Measure ℝ), ¬neutral (drift f t) := by
    rw [ae_iff];simpa using (countable ht).measure_zero volume
  have hd := Measure.dense_of_ae he
  intro hn
  obtain ⟨x,hx,he⟩ := mem_closure_iff_nhds.mp (hd 0) _ hn
  exact hx he

theorem regular (h₁ : ¬badFinite f) (h₂ : ¬badInfinity f) (hc : ¬circuit f) (ht : ∃ p, tr f p≠0) :
    ∃ᶠ g in 𝓝 f, g ∈ U ∧ same g f := by
  have hp := (equilibrium_hyperbolicity_persists h₁ h₂).and (Limit.no_circuit_near h₁ h₂ hc)
  intro he
  obtain ⟨t,hn,⟨⟨h₁,h₂⟩,hc⟩,he⟩ := ((often ht).and_eventually ((drift_limit f).eventually (hp.and he))).exists
  apply he
  refine ⟨(regular_iff _).mpr ?_,drift_same f t⟩
  rintro (h|h|h|h)
  · exact h₁ h
  · exact h₂ h
  · exact hn h
  exact hc h

theorem centered (h₁ : ¬badFinite f) (h₂ : ¬badInfinity f) (hc : ¬circuit f)
    (hv : vel f 0=0) (ht : tr f 0≠0) :
    ∃ᶠ g in 𝓝 f, g ∈ U ∧ vel g 0=0 ∧ same g f := by
  obtain ⟨b,hb⟩ := Zeros.branch_exists hv (fun he => h₁ ⟨0,hv,.inl he⟩)
  let L := fun g => change Id2 (-b g) g
  have he : L f=f := by simp [L,hb.start,change_id]
  have hl : Tendsto L (𝓝 f) (𝓝 (L f)) :=
    (change_contAt continuousAt_const hb.continuous.neg continuousAt_id id_pos.ne').tendsto
  rw [he] at hl
  intro hn
  obtain ⟨g,⟨hg,hq⟩,hz,hn⟩ := ((regular h₁ h₂ hc ⟨0,ht⟩).and_eventually (hb.solves.and (hl.eventually hn))).exists
  have H : Pushes Id2 (-b g) g (L g) := change_spec _ _ _ id_pos.ne'
  apply hn
  refine ⟨H.regular.mpr hg,?_,?_⟩
  · have he : vel g (b g)=0 := hz
    simpa [act_id,he] using H.forward (b g)
  intro p
  simpa [act_id,hq p] using H.boundary p

end Chambers.Unfold
