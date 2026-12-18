module

public import FourCycles.ShiModuli
public import FourCycles.HyperbolicMaxima
public import FourCycles.SmoothChange

@[expose] public section

/-!
# Rational hyperbolic representatives in the five-parameter chart

First perturb within the affine family of Lemma 2.3, then normalize.
The normalization can involve a square root. Approximate by rational
parameters only after returning to the open hyperbolic locus.
-/

namespace FourCycles
open Filter Set
open scoped Topology
noncomputable section

namespace TwoFocus

theorem Represents.hyperbolicMaximum {F : Field} {p : TwoFocus.Params}
    (h : Represents F p) (hf : F.hyperbolicMaximum) : (form p).hyperbolicMaximum := by
  obtain ⟨_,e,⟨r⟩⟩ := h
  refine ⟨e.cycle_count.trans hf.1,fun Γ hΓ => ?_⟩
  have hc := e.symm.hyperbolic (r.symm.smooth.of_le (by norm_num)) (hf.2 _ (e.cycle hΓ))
  have he : e.symm.map '' (e.map '' Γ) = Γ := by
    change e.map.symm '' (e.map '' Γ) = Γ
    simp [image_image]
  rwa [he] at hc

theorem isOpen_maximum : IsOpen {p : TwoFocus.Params | (form p).hyperbolicMaximum} :=
  isOpen_hyperbolicMaximum.preimage coefficients_continuous

def real (q : Fin 5 → ℚ) : TwoFocus.Params := fun i => (q i : ℝ)

/-- In any open parameter neighborhood of any regular maximizer there
is a rational parameter whose four cycles are all hyperbolic. -/
theorem rational_near {p : TwoFocus.Params} (hp : Regular p)
    (h : (form p).cycles.encard = 4) {U : Set TwoFocus.Params} (hu : IsOpen U) (hm : p ∈ U) :
    ∃ q : Fin 5 → ℚ, real q ∈ U ∧ (form (real q)).hyperbolicMaximum := by
  have hd := hp.distinguished
  have hc : ∀ᶠ c in 𝓝 (Flow.coefficients (form p)),
      canonical (Flow.field c) ∈ U ∧ Represents (Flow.field c) (canonical (Flow.field c)) :=
    (hd.continuousAt.eventually_mem (hu.mem_nhds (by
      simpa only [Flow.field_coefficients,canonical_form hp] using hm))).and hd.near
  have hs : AffineFamily.SameData (form p) (form p) :=
    ⟨rfl,rfl,fun _ _ => rfl⟩
  obtain ⟨a,⟨ha,hr⟩,hg⟩ := rational_maxima_near hs h hc
  have hdense : DenseRange real :=
    DenseRange.piMap (X := fun _ : Fin 5 => ℚ) (Y := fun _ => ℝ)
      (f := fun _ r => (r : ℝ)) (fun _ => Rat.denseRange_cast)
  exact hdense.exists_mem_open (hu.inter isOpen_maximum) ⟨_,ha,hr.hyperbolicMaximum hg⟩

end TwoFocus

/-- An open five-parameter ball of maximizers, with rational hyperbolic
representatives dense in it and no affine identifications. -/
theorem Shi.rational_moduli :
    ∃ r > (0:ℝ),
      (∀ p ∈ Metric.ball Shi.base r, (TwoFocus.form p).cycles.encard = 4 ∧
        ThreeOne (TwoFocus.form p)) ∧
      (∀ p ∈ Metric.ball Shi.base r, ∀ q ∈ Metric.ball Shi.base r,
        ∀ e : Conjugacy (TwoFocus.form p) (TwoFocus.form q), e.AffineRep → p = q) ∧
      Metric.ball Shi.base r ⊆ closure {p ∈ Metric.ball Shi.base r |
        p ∈ range TwoFocus.real ∧ (TwoFocus.form p).hyperbolicMaximum} := by
  obtain ⟨r,hr,h,hi,_⟩ := Shi.maximal_family
  refine ⟨r,hr,fun p hp => (h p hp).2,hi,?_⟩
  intro p hp
  apply mem_closure_iff.mpr
  intro U ho hu
  obtain ⟨q,⟨hq,hq'⟩,hm⟩ := TwoFocus.rational_near (h p hp).1 (h p hp).2.1
    (ho.inter Metric.isOpen_ball) ⟨hu,hp⟩
  exact ⟨_,hq,hq',⟨q,rfl⟩,hm⟩

end
end FourCycles
