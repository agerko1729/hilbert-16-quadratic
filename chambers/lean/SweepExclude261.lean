import FanCompare261

/-! Dynamical comparison in a sector at infinity. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine Lift Limit
variable {f g : Coeff} {K : Set Plane} {Y : Plane → ℝ}

theorem Sweep.launch (h : Sweep g K) (hf : Rotor f) :
    ∃ z, Trajectory f z ∧ 0 < (z 0).2 ∧ affine (z 0) ∈ inner K ∧ 0 < spin f (affine (z 0)) := by
  obtain ⟨v,hv,ha⟩ := has_root f
  have hc : Continuous (fun s : ℝ => s • v) := by fun_prop
  have he : ∀ᶠ s in 𝓝 (0:ℝ), s • v ∈ inner K :=
    hc.continuousAt.preimage_mem_nhds ((inner_open h.closed).mem_nhds (by simpa using h.origin))
  obtain ⟨s,hs,hj⟩ := (eventually_mem_nhdsWithin.and (he.filter_mono (nhdsWithin_le_nhds (s:=Ioi 0)))).exists
  let p := s • v
  have hp : 0 < spin f p := by
    rw [show p = s • v from rfl,hf.scale,ha,mul_zero,add_zero]
    exact mul_pos (sq_pos_of_pos hs) (hf.rot _ hv)
  change p ∈ inner K at hj
  obtain ⟨z,hz,hz'⟩ := Solution.complete f (up_disk p)
  have hw : 0 < (z 0).2 := by rw [hz]; exact up_pos _
  have he : affine (z 0) = p := by rw [hz,affine_up]
  have hm : compact f (z 0) ≠ 0 := by
    intro ht
    have hv := (finite_zero hw.ne' ht).2
    rw [he] at hv
    exact spin_move hp hv
  exact ⟨z,hz'.trajectory hm,hw,he.symm ▸ hj,he.symm ▸ hp⟩

theorem Sweep.excluded (h : Sweep g K) (hi : Inward f g) (hu : Horizon f g K Y)
    (hf : f ∈ U) (ho : NoOrbit f) (he : zeros g = zeros f)
    (hd : 0 < det f 0) (ht : 0 < tr f 0) (ht' : 0 < tr g 0) : False := by
  have hr := inward_rotor h.toRotor ht' (he.subset h.base) hd ht (Eventually.of_forall hi)
  obtain ⟨z,hz,hw,hp,hrot⟩ := h.launch hr
  have hs := h.inside hu hz hw ((eventually_ge_atTop 0).mono fun _ ht => h.trap hr hi he.subset hz hw hp ht)
  obtain ⟨b,hb,hE⟩ := energy_floor ⟨hr.base,hd,ht⟩ hz hw
  let S := closure (inner K) ∩ {p | 0 ≤ spin f p} ∩ {p | b ≤ Collar.energy f 0 p}
  have hc : Continuous (Collar.energy f 0) := by
    unfold Collar.energy Collar.metric Collar.dot act; fun_prop
  have hS : IsClosed S := (isClosed_closure.inter
    (isClosed_le continuous_const (spin_cont f))).inter (isClosed_le continuous_const hc)
  have he' : shadow z ⊆ S := by
    apply shadow_sub hS _ hs
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact ⟨⟨subset_closure (h.trap hr hi he.subset hz hw hp ht),(h.rotates hr hi he.subset hz hw hp hrot ht).le⟩,hE t ht⟩
  have h₀ : (0:Plane) ∉ shadow z := by
    intro he
    have ht : b ≤ Collar.energy f 0 0 := (he' he).2
    simp [Collar.energy,Collar.metric,Collar.dot,act_zero] at ht
    exact hb.not_ge ht
  have hwind : Winding f z := ⟨hr,hz,hw,hs,h₀,fun _ h => (he' h).1.2⟩
  obtain ⟨q,hq,hq',hlim⟩ := hwind.stationary hf ho
  have hq'' : vel g q = 0 := he.symm.subset hq'
  rcases h.closure_cases (he' hq).1.1 with hk|hk
  · exact spin_move (h.positive hk (fun he => h₀ (he ▸ hq))) hq''
  have hsad := ((h.turns _ hk.1).resolve_left fun hv => spin_move hv hq'').2
  let B : Face := ⟨q,h.nonzero hk.1⟩
  obtain ⟨w⟩ := B.fan h hq''
  have hfin : (zeros g).Finite := by rw [he]; exact Zeros.finite (regular_of_mem hf) (simple_of_mem hf)
  apply w.no_saddle_end h hr hi hfin hq'' hsad hk hz hw _ hlim
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact ⟨h.trap hr hi he.subset hz hw hp ht,h.rotates hr hi he.subset hz hw hp hrot ht⟩

end Chambers.Wheel