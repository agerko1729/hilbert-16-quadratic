import SingleFloor261

/-! A trapped, positively rotating orbit cannot limit on a
stationary point in the upper region of the model. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Single
open Chambers.Affine Chart Wheel Limit Lift
variable {f g : Coeff} {p : Plane} {u : Space} {z : ℝ → Space}

theorem above_iff (hw : 0 < u.2) : 0 < Y p u ↔ 0 < p.2+(affine u).2 := by
  rw [show Y p u = u.2*(p.2+(affine u).2) by unfold Y affine; field_simp; ring]
  exact mul_pos_iff_of_pos_left hw

namespace Center
variable (h : Center f g p)
include h

theorem rotates (hz : Trajectory g z)
    (hw : 0 < (z 0).2) (hy : 0 < Y p (z 0))
    (ha : 0 < spin g (affine (z 0))) (t : ℝ) (ht : 0 ≤ t) :
    0 < spin g (affine (z t)) := by
  rcases ht.eq_or_lt with rfl|ht
  · exact ha
  let A := fun u => spin g (affine (z u))
  have hd : Differentiable ℝ A := by
    have hh : Differentiable ℝ (spin g) := by unfold spin vel hom wedge; fun_prop
    intro u; exact hh.differentiableAt.comp u (hz.affine_rate (hz.height_pos hw u).ne').differentiableAt
  apply FourCycles.Excursion.upcross (f:=A) ht (fun t _ => hd t) _ ha.le
  intro u hu he
  have hw' := hz.height_pos hw u
  have hmov := hz.affine_moving hw'.ne'
  have hn : affine (z u) ≠ 0 := fun he => hmov (he.symm ▸ h.rotor.base)
  obtain ⟨r,hr⟩ := Equator.proportional hn he
  have hv : r ≠ 0 := by rintro rfl; exact hmov (by simpa using hr)
  have hk := h.inward hn hr ((above_iff hw').mp (h.upper hz hw hy u hu.1)) hv
  change 0 < deriv (fun v => spin g (affine (z v))) u
  rw [(spin_d h.rotor hz hw' he hr).deriv]
  exact neg_pos.mpr (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hw' hk) (h.rotor.rot _ hn))

theorem launch : ∃ z, Trajectory g z ∧ 0 < (z 0).2 ∧ 0 < Y p (z 0) ∧ 0 < spin g (affine (z 0)) := by
  let q : Plane := (1,0)
  have hp : 0 < spin g q := by
    have ha : ang f q = 0 := by simp [q,ang,hom,h.model.rect.2.2.1]
    rw [h.rotor.total,h.angle,ha,add_zero]
    exact h.rotor.rot _ (by intro he; simpa [q] using congrArg Prod.fst he)
  obtain ⟨z,hz,hz'⟩ := Solution.complete g (up_disk q)
  have hw : 0 < (z 0).2 := by rw [hz]; exact up_pos _
  have he : affine (z 0) = q := by rw [hz,affine_up]
  have hm : compact g (z 0) ≠ 0 := by
    intro ht
    have hv := (finite_zero hw.ne' ht).2
    rw [he] at hv
    exact spin_move hp hv
  exact ⟨z,hz'.trajectory hm,hw,(above_iff hw).mpr (by simpa [he,q] using h.first.above),he.symm ▸ hp⟩

theorem nonvacant : ¬NoOrbit f := by
  intro ho
  obtain ⟨z,hz,hw,hy,ha⟩ := h.launch
  have hs := h.stays hz hw hy
  obtain ⟨b,hb,hE⟩ := energy_floor h.source hz hw
  let S := {q : Plane | 0 ≤ p.2+q.2} ∩ {q | 0 ≤ spin g q} ∩ {q | b ≤ Collar.energy g 0 q}
  have hc : Continuous (Collar.energy g 0) := by
    unfold Collar.energy Collar.metric Collar.dot act; fun_prop
  have hS : IsClosed S := ((isClosed_le continuous_const (continuous_const.add continuous_snd)).inter
    (isClosed_le continuous_const (spin_cont g))).inter (isClosed_le continuous_const hc)
  have he' : shadow z ⊆ S := by
    apply shadow_sub hS _ hs
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact ⟨⟨((above_iff (hz.height_pos hw t)).mp (h.upper hz hw hy t ht)).le,
      (h.rotates hz hw hy ha t ht).le⟩,hE t ht⟩
  have h₀ : (0:Plane) ∉ shadow z := by
    intro he
    have ht : b ≤ Collar.energy g 0 0 := (he' he).2
    simp [Collar.energy,Collar.metric,Collar.dot,act_zero] at ht
    exact hb.not_ge ht
  have hwind : Winding g z := ⟨h.rotor,hz,hw,hs,h₀,fun _ h => (he' h).1.2⟩
  obtain ⟨q,hq,hq',_⟩ := hwind.stationary (h.push.regular.mpr h.model.mem) (ho.push h.push)
  have hh := unique h.model h.first ((h.speed q).symm.trans hq') (he' hq).1.1
  have he : q = 0 := add_left_cancel (show p+q=p+0 by simpa using hh)
  exact h₀ (he ▸ hq)

end Center

theorem Model.nonvacant (h : Model f) : ¬NoOrbit f := by
  obtain ⟨p,hp⟩ := h.first
  exact Center.nonvacant ⟨h,hp,change_spec Id2 (-p) f id_pos.ne'⟩

end Chambers.Single