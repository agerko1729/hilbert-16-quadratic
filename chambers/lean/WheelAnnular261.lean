import WheelBox261
import WheelBiasTrap261
import WheelNest261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Node (neg_vel neg_det neg_tr)
open Chambers.Affine Chambers.Limit Chambers.Lift
variable {g : Coeff} {d : ℝ} {K H G S : Set Plane} {z : ℝ → Space} {p : Plane}
namespace Guard
variable (h : Guard g K)
include h

theorem bias_move (hd : d ≠ 0) (hp : p ∈ closure (inner K)) (hh : p ≠ 0) :
    vel (bias g d) p ≠ 0 := by
  rcases h.closure_cases hp with hx|hx
  · exact spin_move ((bias_spin g d p).symm ▸ h.positive hx hh)
  rcases h.moving hx with ha|ha
  · exact spin_move ((bias_spin g d p).symm ▸ ha)
  rw [bias_vel,ha,zero_add]
  exact smul_ne_zero hd hh

theorem shell (hd : d ≠ 0) (hS : IsCompact S) (hs : S ⊆ closure (inner K)) (h₀ : (0:Plane) ∉ S) :
    Box (bias g d) S :=
  ⟨h.toRotor.biased d,hS,fun _ hp => h.bias_move hd (hs hp) (fun he => h₀ (he ▸ hp)),
    fun p hp => (bias_spin g d p).symm ▸ h.closed_spin (hs hp)⟩

theorem strict_inner (hd : d ≠ 0) (hg : (field (bias g d)).PeriodicOrbit G)
    (he : G ⊆ closure (inner K)) : G ⊆ inner K ∧ FourCycles.Surrounds G 0 := by
  refine ⟨?_,h.center he hg fun _ hp hz => Classical.byContradiction fun hn => h.bias_move hd (subset_closure hp) hn hz⟩
  obtain ⟨z,T,hz,hG⟩ := Lift.of_periodic hg
  rw [←lift_eq hG] at he ⊢
  rintro _ ⟨t,rfl⟩
  rcases h.closure_cases (he (mem_range_self t)) with hc|hc
  · exact hc
  rcases lt_or_gt_of_ne hd with hd|hd
  · obtain ⟨u,hu⟩ := (h.past hz.toTrajectory hd (hz.interior t) hc).exists
    exact (hu (he (mem_range_self u))).elim
  obtain ⟨u,hu⟩ := (h.future hz.toTrajectory hd (hz.interior t) hc).exists
  exact (hu (he (mem_range_self u))).elim

theorem inner_orbit (hd : 0<d) (ht : tr (bias g d) 0 < 0) (he : 0 < det (bias g d) 0)
    (hf : (zeros (bias g d)).Finite) :
    ∃ G, (field (bias g d)).PeriodicOrbit G ∧ G ⊆ inner K ∧ FourCycles.Surrounds G 0 := by
  let f := bias g d
  have hr := h.toRotor.biased d
  obtain ⟨z,hz,hw,hp,_⟩ := h.launch hr
  have hneg : vel (-f) 0=0 ∧ 0 < det (-f) 0 ∧ 0 < tr (-f) 0 := by
    rw [neg_vel,hr.base,neg_zero,neg_det,neg_tr]
    exact ⟨rfl,he,neg_pos.mpr ht⟩
  obtain ⟨b,hb,hu⟩ := energy_floor hneg (reverseTrack hz) (by simpa using hw)
  let S := closure (inner K) ∩ {p | b ≤ Collar.energy (-f) 0 p}
  have hc : Continuous (Collar.energy (-f) 0) := by
    unfold Collar.energy Collar.metric Collar.dot act; fun_prop
  have hs : Box f S := h.shell hd.ne'
    (h.compact_inner.inter_right (isClosed_le continuous_const hc)) inter_subset_left (by
      intro he
      have ha : b ≤ Collar.energy (-f) 0 0 := he.2
      simp [Collar.energy,Collar.metric,Collar.dot,act_zero] at ha
      exact hb.not_ge ha)
  obtain ⟨G,hg,hh⟩ := hs.backward hf hz hw (fun t ht =>
    ⟨subset_closure (h.run_bwd hz hd hw hp ht),by simpa using hu (-t) (neg_nonneg.mpr ht)⟩)
  exact ⟨G,hg,h.strict_inner hd.ne' hg (hh.trans inter_subset_left)⟩

theorem annular_orbit (hd : 0<d) (b : Guard (bias g (-2*d)) H) (he : H ⊆ inner K)
    (hf : (zeros (bias g (-d))).Finite) :
    ∃ G, (field (bias g (-d))).PeriodicOrbit G ∧ FourCycles.Surrounds G 0 ∧ G ⊆ (inner H)ᶜ := by
  let f := bias g (-d)
  have ht : bias (bias g (-2*d)) d = f := by rw [bias_add,show -2*d+d = -d by ring]
  let S := closure (inner K) ∩ (inner H)ᶜ
  have hS : Box f S := h.shell (neg_ne_zero.mpr hd.ne')
    (h.compact_inner.inter_right (inner_open b.finiteSize.isClosed).isClosed_compl)
    inter_subset_left (fun hx => hx.2 b.origin)
  obtain ⟨r,hr,hp⟩ := b.point (show ((1,0):Plane) ≠ 0 by simp)
  let p : Plane := r • (1,0)
  have ha : p ∈ inner K := he hp.1
  have hb : p ∉ inner H := fun he => inner_ne he hp.1
  obtain ⟨z,hz,hz'⟩ := Solution.complete f (up_disk p)
  have hw : 0 < (z 0).2 := by rw [hz]; exact up_pos _
  have hh : affine (z 0)=p := by rw [hz,affine_up]
  have hm : compact f (z 0) ≠ 0 := fun he =>
    hS.moving _ ⟨subset_closure ha,hb⟩ (hh ▸ (finite_zero hw.ne' he).2)
  have hT := hz'.trajectory hm
  have hu (t : ℝ) (hu : 0≤t) : affine (z t) ∈ S := by
    refine ⟨subset_closure (h.run_fwd hT (neg_neg_of_pos hd) hw (hh.symm ▸ ha) hu),fun he => hb ?_⟩
    rw [←hh]
    exact b.run_bwd (ht.symm ▸ hT) hd (hT.height_pos hw t) he hu
  obtain ⟨G,hg,hk⟩ := hS.forward hf hT hw ((eventually_ge_atTop 0).mono hu)
  exact ⟨G,hg,(h.strict_inner (neg_ne_zero.mpr hd.ne') hg (hk.trans inter_subset_left)).2,
    hk.trans inter_subset_right⟩

theorem two_bias (hd : 0<d) (b : Guard (bias g (-2*d)) H) (he : H ⊆ inner K)
    (hf : (zeros (bias g (-d))).Finite) (ht : tr (bias g (-d)) 0 < 0) (hv : 0 < det (bias g (-d)) 0) :
    ∃ G J, (field (bias g (-d))).PeriodicOrbit G ∧ FourCycles.Surrounds G 0 ∧
      (field (bias g (-d))).PeriodicOrbit J ∧ FourCycles.Surrounds J 0 ∧ G≠J := by
  obtain ⟨G,hg,hs,hside⟩ := h.annular_orbit hd b he hf
  have heq : bias (bias g (-2*d)) d = bias g (-d) := by rw [bias_add,show -2*d+d= -d by ring]
  have ha := b.inner_orbit hd
  rw [heq] at ha
  obtain ⟨J,hj,hu,hmark⟩ := ha ht hv hf
  refine ⟨G,J,hg,hs,hj,hmark,?_⟩
  obtain ⟨z,_,_,_,rfl⟩ := hg
  exact fun he => hside (mem_range_self 0) (hu (he.subset (mem_range_self 0)))

end Guard
end Chambers.Wheel
