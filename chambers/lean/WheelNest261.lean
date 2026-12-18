import WheelBias261
import WheelPlace261
open Set Function
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f g : Coeff} {K G : Set Plane} {m p : Plane}

theorem Guard.contract (h : Guard g K) (hp : p ∈ closure (inner K))
    {r : ℝ} (hr : r ∈ Ico 0 1) : r • p ∈ inner K := by
  intro s hs
  rw [smul_smul]
  exact h.clear_open_chord hp
    ⟨mul_nonneg hs.1 hr.1,(mul_le_of_le_one_left hr.1 hs.2).trans_lt hr.2⟩

theorem Guard.inside (h : Guard g K) (hG : G ⊆ closure (inner K))
    (hc : FourCycles.Surrounds G m) : m ∈ inner K := by
  by_contra hn
  have h₀ : m ≠ 0 := fun he => hn (he.symm ▸ h.origin)
  let B : Face := ⟨m,h₀⟩
  let step := fun s : ℝ => s • m
  have hd : Continuous step := by unfold step; fun_prop
  have hu : step '' Ici 1 ⊆ connectedComponentIn Gᶜ m := by
    apply (isPreconnected_Ici.image _ hd.continuousOn).subset_connectedComponentIn
      ⟨1,le_rfl,one_smul _ _⟩
    rintro _ ⟨s,hs,rfl⟩ he
    rcases (show 1 ≤ s from hs).eq_or_lt with rfl|ht
    · exact hc.1 (by simpa [step] using he)
    have hp := h.contract (hG he) ⟨(inv_pos.mpr (zero_lt_one.trans ht)).le,inv_lt_one_of_one_lt₀ ht⟩
    apply hn
    simpa [step,(zero_lt_one.trans ht).ne'] using hp
  obtain ⟨M,hM⟩ := (hc.2.isCompact_closure.image B.cont_x).bddAbove
  have ht : 1 ≤ |M|+1 := by linarith [abs_nonneg M]
  have hh := hM (mem_image_of_mem B.X (subset_closure (hu (mem_image_of_mem step ht))))
  have hv (s : ℝ) : B.X (step s)=s := by
    change B.X (s • B.e)=s
    rw [←B.mid,←B.scale,B.x_point,mul_one]
  rw [hv] at hh
  linarith [le_abs_self M]

theorem Guard.center (h : Guard g K) (hG : G ⊆ closure (inner K))
    (hc : (field f).PeriodicOrbit G) (hz : ∀ v ∈ inner K, vel f v=0 → v=0) :
    FourCycles.Surrounds G 0 := by
  obtain ⟨m,⟨hm,_⟩,hs,_⟩ := FourCycles.periodic_orbit_mark hc
  rw [field_eval] at hm
  exact hz _ (h.inside hG hs) hm ▸ hs

theorem lift_eq {z : ℝ → Space} (he : range z = Lift.up '' G) :
    range (affine ∘ z) = G := by
  rw [range_comp,he,image_image]
  simp

theorem periodic_guard (h : Rotor g) (hd : 0 < det g 0)
    (hg : (field g).PeriodicOrbit G) (hs : FourCycles.Surrounds G 0) : Guard g G := by
  obtain ⟨z,T,hz,he⟩ := Lift.of_periodic hg
  obtain ⟨v,hv,ha⟩ := has_root g
  obtain ⟨q,hq,hh⟩ := Collar.meet hs hv
  have hc : Anchored g 0 G := ⟨lift_eq he ▸ closed_carrier hz,q,hq,line_ang hv ha hh⟩
  exact hc.guard h hd

end Chambers.Wheel
