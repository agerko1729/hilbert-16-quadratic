import PivotRoute261
import FourCycles.ChordRotation

/-! The angular inequality of the pinned four-cycle proof gives
the same compact recurrence criterion for a periodic orbit. -/
open Set Filter
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine Chambers.Sense
variable {f : Coeff} {K : Set Plane} {p q : Plane} {z : ℝ → Space} {T : ℝ}

theorem turns_on_orbit (h : (field f).PeriodicOrbit K) (hp : vel f p = 0)
    (hs : FourCycles.Surrounds K p) (hq : q ∈ K) :
    0 < Network.sense f p * wedge (q-p) (vel f q) := by
  obtain ⟨z,hz,hmo,⟨T,hT,hper⟩,rfl⟩ := h
  let L : FourCycles.Loop (field f) := ⟨z,hz,hmo,T,hT,hper⟩
  obtain ⟨v,hv,ha⟩ := has_root f
  obtain ⟨B,rfl⟩ := FourCycles.Frame.exists_frame v hv
  have ht : (field f).T B.v = 0 := (field_T _ _).trans ha
  have hn : q ≠ p := by intro he; exact hs.1 (he ▸ hq)
  obtain ⟨t,rfl⟩ := hq
  have hh := B.chords_angular ht L hs ((field_eval f p).trans hp) ⟨t,t,rfl,rfl,le_rfl,le_rfl⟩ hn
  unfold FourCycles.Field.angular at hh
  rw [field_eval] at hh
  have he : (field f).Y.dx p = Network.sense f p := by
    unfold field FourCycles.Poly.dx Network.sense jac; ring
  rw [he] at hh
  exact hh

theorem round_orbit (h : ClosedOrbit f z T) :
    ∃ p, Round f p (range (affine ∘ z)) := by
  let x := affine ∘ z
  have hx : Continuous x := continuous_iff_continuousAt.mpr
    (fun t => (h.toTrajectory.affine_rate (h.interior t).ne').continuousAt)
  have he : range x = x '' Icc 0 T := by
    apply Subset.antisymm _ (image_subset_range _ _)
    rintro _ ⟨t,rfl⟩
    obtain ⟨s,hs,hs'⟩ := h.periodic.exists_mem_Ico h.pos t 0
    exact ⟨s,⟨hs.1,by linarith [hs.2]⟩,congrArg affine hs'.symm⟩
  have hc : IsCompact (range x) := by rw [he]; exact isCompact_Icc.image hx
  obtain ⟨p,hp,hd,hm,_⟩ := h.encloses
  refine ⟨p,hp,hd,hc,hm.1,?_,?_,fun _ hq _ => turns_on_orbit h.projects hp hm hq,?_⟩
  · rintro _ ⟨t,rfl⟩ _
    exact at_range h.toTrajectory h.interior t
  · rintro _ ⟨t,rfl⟩ hv
    exact (h.toTrajectory.affine_moving (h.interior t).ne' hv).elim
  intro F hF
  have he := hF.2 z h.toTrajectory h.interior (fun t => mem_range_self t) h.pos
  simp [show z T = z 0 by simpa using h.periodic 0] at he

theorem Round.covers (h : Round f p K) {v : Plane} (hv : v ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ p+t • v ∈ K := by
  by_contra! hn
  let F := fun q => Network.sense f p*stereographic v (q-p)
  have hn' (q : Plane) (hq : q ∈ K) : q-p ≠ 0 := sub_ne_zero.mpr fun he => h.outside (he ▸ hq)
  have hg (q : Plane) (hq : q ∈ K) : 0 < gap v (q-p) := by
    apply gap_pos hv (hn' _ hq)
    rintro ⟨t,ht,he⟩
    exact hn t ht (by rw [←he,show p+(q-p)=q by abel]; exact hq)
  apply h.closed F
  refine ⟨fun q hq => continuousAt_const.mul ((stereo_cont (hg _ hq).ne').comp (f:=fun x => x-p)
    (continuousAt_id.sub continuousAt_const)),?_⟩
  intro z hz hw hK
  apply strictMono_of_deriv_pos
  intro t
  let u := fun t => affine (z t)-p
  let w := (z t).2 • vel f (affine (z t))
  have hu : HasDerivAt u w t := (hz.affine_rate (hw t).ne').sub_const _
  have hv' : u t ≠ 0 := hn' _ (hK t)
  rw [split hv' w] at hu
  have ht := stereo_rate hu hv hv' (hg _ (hK t)).ne'
  have hd : HasDerivAt (F ∘ (affine ∘ z))
      (Network.sense f p * wedge (u t) w / Affine.sq (u t) * length v (u t)/gap v (u t)) t :=
    (ht.const_mul (Network.sense f p)).congr_deriv (by ring)
  rw [hd.deriv]
  have hp : 0 < Network.sense f p*wedge (u t) w := by
    have hk := mul_pos (hw t) (h.turns _ (hK t) (hz.affine_moving (hw t).ne'))
    simp only [w,u,wedge,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at *
    linarith only [hk]
  exact div_pos (mul_pos (div_pos hp (sq_pos hv'))
    (Real.sqrt_pos.mpr (mul_pos (sq_pos hv) (sq_pos hv')))) (hg _ (hK t))

end Chambers.Wheel