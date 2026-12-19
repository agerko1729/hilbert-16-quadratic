import SkiesMiddleRadius261
import WheelRadial261

/-! A bounded wall around the focus is incompatible with a
one-orbit test along detunings and a smaller periodic image. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f : Coeff} {K : Set Plane}

theorem Guard.source_obstruction (h : Guard f K) (ha : Separate f K)
    (hl : LeadingRegular f) (hs : SimpleZeros f) (hd : 0<det f 0)
    (ht : 0≤tr f 0)
    (hu : ∀ᶠ d in 𝓝[>] (0:ℝ), noPair (bias f d))
    (hp : ((field f).hyperbolicNest 0).Nonempty ∨ (tr f 0 = 0 ∧ Hopf.first f 0<0)) : False := by
  have hb : ∀ᶠ d in 𝓝[>] (0:ℝ), ∃G,(field (bias f (2*d))).PeriodicOrbit G ∧ G ⊆ inner K := by
    rcases hp with ⟨G,⟨⟨hg,hz,hc⟩,he⟩⟩|⟨ht,hp⟩
    · obtain ⟨_,_,_,hh⟩ := Capture.uniform he hg.1 (inner_open h.finiteSize.isClosed) (h.enclosed ha hd hg.1 hc)
      filter_upwards [((physical_params.tendsto f).comp (bias_limit f 2)).eventually hh] with t ht
      simp only [Function.comp_apply,FourCycles.Flow.field_coefficients] at ht
      obtain ⟨J,hj,_,hx,_⟩ := ht
      exact ⟨J,hj.1,hx⟩
    filter_upwards [weak_birth h.base ht hd (t:=2) (by linarith)
      ((inner_open h.finiteSize.isClosed).mem_nhds h.origin)] with d hd
    obtain ⟨G,hg,he⟩ := hd
    exact ⟨G,hg.1.1.1,he⟩
  have ht₁ := (bias_limit f 1).eventually ((nearby hl hs hd).and
    ((Zeros.leading_persists hl).and (Zeros.simple_persists hl hs)))
  have ht₂ := (bias_limit f 2).eventually (nearby hl hs hd)
  simp only [one_mul] at ht₁
  obtain ⟨d,⟨G,hG,hsub⟩,⟨⟨_,hv⟩,hl',hs'⟩,⟨_,hv'⟩,hu,hh⟩ :=
    (hb.and (ht₁.and (ht₂.and (hu.and self_mem_nhdsWithin)))).exists
  change 0<d at hh
  have ht' : 0<tr (bias f d) 0 := by rw [bias_tr];linarith only [hh,ht]
  have hm := (h.strict_inner (mul_pos (by norm_num : (0:ℝ)<2) hh).ne' hG (hsub.trans subset_closure)).2
  have hg := periodic_guard (h.toRotor.biased _) hv' hG hm
  have he := (two_tilt h hh hg (RegularRim.of_orbit hG) hsub ht' hv hl'.1 hs').self_of_nhds
  rw [tilt_base] at he
  exact he hu
end Chambers.Wheel