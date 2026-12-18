import CapTrap261

/-! Positive motion in the half-plane gives a fully affine compact
limit set. It can contain neither the common source nor any other
equilibrium, so it would force recurrent dynamics. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine Lift Limit
variable {f g : Coeff} {d : ℝ} {z : ℝ → Space}

theorem shadow_sub {S : Set Plane} (hS : IsClosed S) (hz : ∀ᶠ t in atTop, affine (z t) ∈ S)
    (hi : ∀ p ∈ omega z, 0 < p.2) : shadow z ⊆ S := by
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨l,hl,he⟩ := mapClusterPt_iff_ultrafilter.mp hp
  exact hS.mem_of_tendsto ((chart_cont (hi p hp)).tendsto.comp he) (hz.filter_mono hl)

theorem Cap.launch (h : Cap g d) (hf : Rotor f) :
    ∃ z, Trajectory f z ∧ 0 < (z 0).2 ∧ (affine (z 0)).2 < d ∧ 0 < spin f (affine (z 0)) := by
  obtain ⟨p,hp',ha,hj⟩ : ∃ p ≠ (0:Plane), ang f p = 0 ∧ p.2 < d := by
    obtain ⟨v,hv,ha⟩ := has_root f
    by_cases he : v.2 ≤ 0
    · exact ⟨v,hv,ha,he.trans_lt h.depth⟩
    refine ⟨-v,neg_ne_zero.mpr hv,line_ang hv ha (by simp [wedge]; ring),?_⟩
    exact (neg_neg_of_pos (lt_of_not_ge he)).trans h.depth
  have hp : 0 < spin f p := by rw [hf.total,ha,add_zero]; exact hf.rot _ hp'
  obtain ⟨z,hz,hz'⟩ := Solution.complete f (up_disk p)
  have hw : 0 < (z 0).2 := by rw [hz]; exact up_pos _
  have he : affine (z 0) = p := by rw [hz,affine_up]
  have hm : compact f (z 0) ≠ 0 := by
    intro ht
    have hv := (finite_zero hw.ne' ht).2
    rw [he] at hv
    exact spin_move hp hv
  exact ⟨z,hz'.trajectory hm,hw,he.symm ▸ hj,he.symm ▸ hp⟩

theorem Cap.excluded (h : Cap g d) (hi : StrictOrder f g) (hu : UniqueLine f)
    (hf : f ∈ U) (ho : NoOrbit f) (he : zeros g = zeros f)
    (hd : 0 < det f 0) (ht : 0 < tr f 0) (ht' : 0 < tr g 0) : False := by
  have hr := inward_rotor h.toRotor ht' (he.subset h.base) hd ht (Eventually.of_forall hi.weak)
  obtain ⟨z,hz,hw,hp,hrot⟩ := h.launch hr
  have hs := h.inside hi hu hz hw hp
  obtain ⟨b,hb,hE⟩ := energy_floor ⟨hr.base,hd,ht⟩ hz hw
  let S := {p : Plane | p.2 ≤ d} ∩ {p | 0 ≤ spin f p} ∩ {p | b ≤ Collar.energy f 0 p}
  have hc : Continuous (Collar.energy f 0) := by
    unfold Collar.energy Collar.metric Collar.dot act; fun_prop
  have hS : IsClosed S := ((isClosed_le continuous_snd continuous_const).inter
    (isClosed_le continuous_const (spin_cont f))).inter (isClosed_le continuous_const hc)
  have he' : shadow z ⊆ S := by
    apply shadow_sub hS _ hs
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact ⟨⟨(h.trap hi hz hw hp ht).le,(h.rotates hr hi hz hw hp hrot ht).le⟩,hE t ht⟩
  have h₀ : (0:Plane) ∉ shadow z := by
    intro he
    have ht : b ≤ Collar.energy f 0 0 := (he' he).2
    simp [Collar.energy,Collar.metric,Collar.dot,act_zero] at ht
    exact hb.not_ge ht
  have hwind : Winding f z := ⟨hr,hz,hw,hs,h₀,fun _ h => (he' h).1.2⟩
  obtain ⟨p,hp,hp',_⟩ := hwind.stationary hf ho
  exact spin_move (h.positive (he' hp).1.1 (fun he => h₀ (he ▸ hp))) (he.symm.subset hp')

end Chambers.Wheel
