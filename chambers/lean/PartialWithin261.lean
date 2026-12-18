import PartialAvoid261

/-! Local inward comparison, allowing saddles to move outside
the open region enclosed by the new guard. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine Lift Limit
variable {f g : Coeff} {K : Set Plane}

theorem Guard.winds_within (h : Guard g K) (hf : Rotor f) (hs : vel f 0 = 0 ∧ 0 < det f 0 ∧ 0 < tr f 0)
    (hin : PartialTurn f g K) (hfin : (zeros g).Finite) :
    ∃ z, Winding f z ∧ shadow z ⊆ closure (inner K) ∧
      ∀ᶠ t in atTop, affine (z t) ∈ inner K ∧ 0 < spin f (affine (z t)) := by
  obtain ⟨z,hz,hw,hp,hrot,he⟩ := h.choose_seed hf hfin
  obtain ⟨d,hd,hE⟩ := energy_floor hs hz hw
  let S := closure (inner K) ∩ {p | 0 ≤ spin f p} ∩ {p | d ≤ Collar.energy f 0 p}
  have hc : Continuous (Collar.energy f 0) := by
    unfold Collar.energy Collar.metric Collar.dot act; fun_prop
  have hS : IsCompact S := (h.compact_inner.inter_right (isClosed_le continuous_const
    (spin_cont f))).inter_right (isClosed_le continuous_const hc)
  have ht (t : ℝ) (ht : 0 ≤ t) : affine (z t) ∈ inner K ∧ 0 < spin f (affine (z t)) :=
    ⟨h.trap_within hf hin he hz hw hp ht,h.rotates_within hf hin he hz hw hp hrot ht⟩
  have hi : omega z ⊆ up '' S := by
    apply omega_sub (hS.image continuous_up).isClosed
    filter_upwards [eventually_ge_atTop 0] with t ht'
    exact ⟨_,⟨⟨subset_closure (ht t ht').1,(ht t ht').2.le⟩,hE t ht'⟩,
      up_affine (hz.mem t) (hz.height_pos hw t)⟩
  have hu : shadow z ⊆ S := by
    rintro _ ⟨q,hq,rfl⟩
    obtain ⟨_,hm,rfl⟩ := hi hq
    simpa using hm
  have h₀ : (0:Plane) ∉ shadow z := by
    intro he
    have ht : d ≤ Collar.energy f 0 0 := (hu he).2
    simp [Collar.energy,Collar.metric,Collar.dot,act_zero] at ht
    exact hd.not_ge ht
  have hg : ∀ p ∈ omega z, 0 < p.2 := by
    intro p hp
    obtain ⟨q,_,rfl⟩ := hi hp
    exact up_pos _
  exact ⟨z,⟨hf,hz,hw,hg,h₀,fun _ h => (hu h).1.2⟩,fun _ h => (hu h).1.1,
    (eventually_ge_atTop 0).mono ht⟩

theorem Guard.excluded_within (h : Guard g K) (hf : Rotor f) (hd : 0 < det f 0) (ht : 0 < tr f 0)
    (hu : f ∈ U) (ho : NoOrbit f) (hin : PartialTurn f g K) (hfin : (zeros g).Finite)
    (hsep : ∀ p ∈ closure (inner K), vel f p = 0 → p = 0) : False := by
  obtain ⟨z,hz,hsub,_⟩ := h.winds_within hf ⟨hf.base,hd,ht⟩ hin hfin
  obtain ⟨p,hp,hv,_⟩ := hz.stationary hu ho
  exact hz.outside (hsep _ (hsub hp) hv ▸ hp)

end Chambers.Wheel
