import TrineTrap261

/-! A trapped trajectory of the earlier field cannot converge
to infinity or to a finite stationary point in the sector. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Trine.Data.Favors
open Chambers.Affine Wheel Lift Limit
variable {w r : Data} {K : Set Plane} {t : ℝ} (h : w.Favors r)
include h

theorem start (hk : r.Guard K) : ∃ z, Trajectory w.center z ∧ 0 < (z 0).2 ∧
    ∀ t ≥ (0:ℝ), z t ∈ w.domain r K := by
  let P := fun t : ℝ => (t,(0:ℝ))
  have hY (t : ℝ) : 0 < w.Y (P t) := by simp [P,Y,h.early.v]
  have hc : Continuous P := by fun_prop
  have he : w.transfer r (P 0)=0 := by
    unfold transfer
    change r.place (w.pz 0) (w.pu 0)=0
    have ha : w.place w.v 0=0 := Good.corner
    rw [←ha,w.z_at,h.early.u_at h.early.v,ha,←h.v,Good.corner]
  have ht : ∀ᶠ t in 𝓝 (0:ℝ), w.transfer r (P t) ∈ Wheel.inner K :=
    ((h.early.ctrans (hY 0) r).comp hc.continuousAt).preimage_mem_nhds
      ((inner_open hk.closed).mem_nhds (by simpa [he] using hk.toSweep.origin))
  obtain ⟨t,ht,hp⟩ := (eventually_mem_nhdsWithin.and (ht.filter_mono (nhdsWithin_le_nhds (s:=Ioi 0)))).exists
  obtain ⟨z,hz,hz'⟩ := Solution.complete w.center (up_disk (P t))
  have hw : 0 < (z 0).2 := by rw [hz];exact up_pos _
  have he : affine (z 0)=P t := by rw [hz,affine_up]
  have hm : compact w.center (z 0) ≠ 0 := by
    intro hh
    have hv := (finite_zero hw.ne' hh).2
    rw [he] at hv
    have hn : P t ≠ 0 := fun he => (show 0 < t from ht).ne' (congrArg Prod.fst he)
    exact h.early.stop (hY _) hn (by simp [Wheel.spin,wedge,hv]) (by simp [hv])
  have hs := hz'.trajectory hm
  refine ⟨z,hs,hw,fun u hu => h.trap hk hs hw (by rw [he]; exact hY t) ?_ hu⟩
  change w.transfer r (affine (z 0)) ∈ Wheel.inner K
  rwa [he]

theorem free (hf : w.f ∈ U) (hn : NoOrbit w.f) : r.f ∈ U ∧ NoOrbit r.f := by
  apply h.late.reject
  intro S hS
  obtain ⟨K,hK⟩ := h.late.guard hS
  have hr := h.rotor hS.rot
  obtain ⟨z,hz,hw,ht⟩ := h.start hK
  obtain ⟨hc,hd,hy⟩ := w.safe r hK h.late
  have hs := Repulsion.stays hc hd (fun _ hq => h.pole hK hq) hz hw ht
  apply hr.bounded_turn (w.frame.regular.mpr hf) (hn.push w.frame)
    h.early.lift_index h.early.lift_trace hz hw hs
  rintro _ ⟨q,hq,rfl⟩
  have hv := hy _ (omega_sub hc.isClosed ((eventually_ge_atTop 0).mono ht) hq)
  rw [w.affineY (hs _ hq).ne'] at hv
  exact h.early.stop (pos_of_mul_pos_right hv (hs _ hq).le)

end Chambers.Trine.Data.Favors