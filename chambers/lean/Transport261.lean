import Clock261
import Symmetry261
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Orbital equivalence on the compactification with a variable speed.
The variational solution needs an additive correction in the flow
direction because the clock depends on the initial condition. -/
open Filter Set Function
open scoped Topology
noncomputable section
namespace Chambers

theorem dot_sub_smul (x y z : Space) (b : ℝ) : dot x (y-b • z) = dot x y - b * dot x z := by
  simp [dot]
  ring

/-- B may have a singular radial derivative. Injectivity of its
differential is required only on tangent vectors. -/
structure Transport (f g : Coeff) (B : Space → Space) (s : Space → ℝ) : Prop where
  sm : ∀ p ∈ disk, ContDiffAt ℝ 2 B p
  sm_rate : ∀ p ∈ disk, ContDiffAt ℝ 1 s p
  bound : ∃ c : ℝ, 0 < c ∧ ∀ p ∈ disk, c ≤ s p
  hemis : MapsTo B disk disk
  inj : InjOn B disk
  tang : ∀ p ∈ disk, ∀ v : Space, dot p v = 0 → dot (B p) (fderiv ℝ B p v) = 0
  immersion : ∀ p ∈ disk, ∀ v : Space, dot p v = 0 → fderiv ℝ B p v = 0 → v = 0
  lift : ∀ p ∈ disk, ∀ᶠ w in 𝓝 p, fderiv ℝ B w (compact f w) = s w • compact g (B w)
  saddles : ∀ p, saddle f p → saddle g (B p)

namespace Transport

variable {f g : Coeff} {B : Space → Space} {s : Space → ℝ}
  {p : Space} {z v : ℝ → Space} {T : ℝ} (H : Transport f g B s)
include H

theorem pos (hp : p ∈ disk) : 0 < s p := by
  obtain ⟨c,hc,h⟩ := H.bound
  exact lt_of_lt_of_le hc (h p hp)

theorem vector (hp : p ∈ disk) : fderiv ℝ B p (compact f p) = s p • compact g (B p) :=
  (H.lift p hp).self_of_nhds

theorem speed (hz : Trajectory f z) : Speed (s ∘ z) := by
  obtain ⟨c,hc,h⟩ := H.bound
  refine ⟨continuous_iff_continuousAt.2 ?_,c,hc,fun t => h _ (hz.mem t)⟩
  intro t
  exact (H.sm_rate _ (hz.mem t)).continuousAt.comp (hz.ode t).continuousAt

theorem motion_deriv (hz : Trajectory f z) (t : ℝ) :
    HasDerivAt (B ∘ z) (s (z t) • compact g (B (z t))) t := by
  rw [← H.vector (hz.mem t)]
  exact ((H.sm _ (hz.mem t)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
    (hz.ode t)

theorem moving (hz : Trajectory f z) (t : ℝ) : compact g (B (z t)) ≠ 0 := by
  intro he
  apply hz.moving t
  apply H.immersion _ (hz.mem t) _ (tangent_compact f _ (hz.mem t))
  rw [H.vector (hz.mem t),he,smul_zero]

theorem motion (hz : Trajectory f z) (h : Speed (s ∘ z)) :
    Trajectory g ((B ∘ z) ∘ h.iso.symm) where
  mem t := H.hemis (hz.mem _)
  moving t := H.moving hz _
  ode t := by
    have hd := (H.motion_deriv hz (h.iso.symm t)).scomp t (h.backwards t)
    simp only [Function.comp_apply,smul_smul,inv_mul_cancel₀ (H.pos (hz.mem _)).ne',
      one_smul] at hd
    exact hd

theorem orbit (hz : ClosedOrbit f z T) (h : Speed (s ∘ z)) :
    ClosedOrbit g ((B ∘ z) ∘ h.iso.symm) (h.iso T) where
  toTrajectory := H.motion hz.toTrajectory h
  pos := h.zero ▸ h.iso.strictMono hz.pos
  periodic t := by
    have hp : Periodic (s ∘ z) T := fun r => congrArg s (hz.periodic r)
    simp only [Function.comp_apply,h.shift hp,hz.periodic (h.iso.symm t)]
  simple := by
    intro t ht u hu he
    have hm : MapsTo h.iso.symm (Ico 0 (h.iso T)) (Ico 0 T) := by
      intro r hr
      exact ⟨h.zero_inv ▸ h.iso.symm.monotone hr.1,
        (h.iso.symm_apply_apply T) ▸ h.iso.symm.strictMono hr.2⟩
    exact h.iso.symm.injective (hz.simple (hm ht) (hm hu) (H.inj (hz.mem _) (hz.mem _) he))

theorem carry_edge {p q : Space} (he : edge f p q) : edge g (B p) (B q) := by
  obtain ⟨hp,hq,z,hz,hzp,hzq⟩ := he
  let h := H.speed hz
  exact ⟨H.saddles _ hp, H.saddles _ hq, _, H.motion hz h,
    ((H.sm _ hp.1).continuousAt.tendsto.comp hzp).comp h.iso.symm.tendsto_atBot,
    ((H.sm _ hq.1).continuousAt.tendsto.comp hzq).comp h.iso.symm.tendsto_atTop⟩

theorem carry_circuit : circuit f → circuit g := by
  rintro ⟨a,ha⟩
  exact ⟨B a, Relation.TransGen.lift B (fun _ _ h => H.carry_edge h) _ _ ha⟩

theorem dB_smooth (hp : p ∈ disk) : ContDiffAt ℝ 1 (fderiv ℝ B) p :=
  (H.sm p hp).fderiv_right (by norm_num)

theorem variation_vector (hp : p ∈ disk) (u : Space) :
    fderiv ℝ (fderiv ℝ B) p (compact f p) u + fderiv ℝ B p (fderiv ℝ (compact f) p u) =
      s p • fderiv ℝ (compact g) (B p) (fderiv ℝ B p u) +
        fderiv ℝ s p u • compact g (B p) := by
  have he : (fun w => fderiv ℝ B w (compact f w)) =ᶠ[𝓝 p]
      (fun w => s w • compact g (B w)) := H.lift p hp
  have hd := ((H.sm p hp).differentiableAt (by norm_num)).hasFDerivAt
  have hdd := ((H.dB_smooth hp).differentiableAt one_ne_zero).hasFDerivAt
  have hds := ((H.sm_rate p hp).differentiableAt one_ne_zero).hasFDerivAt
  have hf := (diff_compact_all f p).hasFDerivAt
  have hg := (diff_compact_all g (B p)).hasFDerivAt
  have hi := (hdd.clm_apply hf).unique ((hds.smul (hg.comp p hd)).congr_of_eventuallyEq he)
  have hh := congrArg (fun L : Space →L[ℝ] Space => L u) hi
  have hs := ((H.sm p hp).isSymmSndFDerivAt (by simp)).eq (compact f p) u
  rw [hs,add_comm]
  exact hh

theorem variation_deriv (hz : Trajectory f z)
    (hv : ∀ t, HasDerivAt v (fderiv ℝ (compact f) (z t) (v t)) t) (t : ℝ) :
    HasDerivAt (fun a => fderiv ℝ B (z a) (v a))
      (s (z t) • fderiv ℝ (compact g) (B (z t)) (fderiv ℝ B (z t) (v t)) +
        fderiv ℝ s (z t) (v t) • compact g (B (z t))) t := by
  rw [← H.variation_vector (hz.mem t)]
  exact (((H.dB_smooth (hz.mem t)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
    t (hz.ode t)).clm_apply (hv t)

theorem variation_rate (hz : Trajectory f z)
    (hv : ∀ t, HasDerivAt v (fderiv ℝ (compact f) (z t) (v t)) t) :
    Continuous (fun t => fderiv ℝ s (z t) (v t)) := by
  apply continuous_iff_continuousAt.2
  intro t
  exact (((H.sm_rate _ (hz.mem t)).continuousAt_fderiv one_ne_zero).comp
    (hz.ode t).continuousAt).clm_apply (hv t).continuousAt

theorem variation_corrected (hz : Trajectory f z)
    (hv : ∀ t, HasDerivAt v (fderiv ℝ (compact f) (z t) (v t)) t)
    (a : ℝ → ℝ) (ha : ∀ t, HasDerivAt a (fderiv ℝ s (z t) (v t)) t) (t : ℝ) :
    HasDerivAt (fun r => fderiv ℝ B (z r) (v r) - a r • compact g (B (z r)))
      (s (z t) • fderiv ℝ (compact g) (B (z t))
        (fderiv ℝ B (z t) (v t) - a t • compact g (B (z t)))) t := by
  have hp := (diff_compact_all g (B (z t))).hasFDerivAt.comp_hasDerivAt t
    (H.motion_deriv hz t)
  have ht := (H.variation_deriv hz hv t).sub ((ha t).smul hp)
  simp only [Function.comp_apply,map_smul] at ht
  rw [map_sub,map_smul,smul_sub,smul_comm (s (z t)) (a t)]
  rw [add_sub_add_right_eq_sub] at ht
  exact ht

theorem carry_neutral : neutral f → neutral g := by
  rintro ⟨z,T,hz,v,hv,hd,hi,b,hb⟩
  let h := H.speed hz.toTrajectory
  let a := duration (fun t => fderiv ℝ s (z t) (v t))
  have ha : ∀ t, HasDerivAt a (fderiv ℝ s (z t) (v t)) t :=
    duration_deriv (H.variation_rate hz.toTrajectory hv)
  have ha₀ : a 0 = 0 := by simp [a,duration]
  let u := fun r => fderiv ℝ B (z r) (v r) - a r • compact g (B (z r))
  refine ⟨(B ∘ z) ∘ h.iso.symm, h.iso T, H.orbit hz h, u ∘ h.iso.symm,?_,?_,?_,?_⟩
  · intro t
    have he := (H.variation_corrected hz.toTrajectory hv a ha (h.iso.symm t)).scomp t
      (h.backwards t)
    simp only [Function.comp_apply,smul_smul,inv_mul_cancel₀ (H.pos (hz.mem _)).ne',
      one_smul] at he
    exact he
  · intro t
    let r := h.iso.symm t
    change dot (B (z r)) (u r) = 0
    unfold u
    rw [dot_sub_smul, H.tang _ (hz.mem r) _ (hd r), tangent_compact _ _ (H.hemis (hz.mem r))]
    simp
  · intro r hr
    simp only [Function.comp_apply, h.zero_inv, u, ha₀, zero_smul, sub_zero] at hr
    apply hi (r / s (z 0))
    apply sub_eq_zero.mp
    apply H.immersion _ (hz.mem 0)
    · rw [dot_sub_smul, hd, tangent_compact _ _ (hz.mem 0)]
      simp
    · rw [map_sub,map_smul,H.vector (hz.mem 0),smul_smul,
        div_mul_cancel₀ r (H.pos (hz.mem 0)).ne', hr, sub_self]
  · refine ⟨b * s (z 0) - a T,?_⟩
    have zp : z T = z 0 := by simpa using hz.periodic 0
    simp only [Function.comp_apply,h.iso.symm_apply_apply,h.zero_inv,u,zp,ha₀,
      zero_smul,sub_zero,hb,map_add,map_smul,H.vector (hz.mem 0),smul_smul,sub_smul]
    abel

end Transport
end Chambers
