import FenceTrap261
import WindingLoop261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Fence
open Chambers.Affine Chambers.Wheel Lift Limit
open Chambers.Single (X Y west east above_iff)
variable {r : Data} {m : Plane} {f : Coeff} {z : ℝ → Space} {v : Plane}

def lateral (r : Data) (m v : Plane) := m.1+v.1 ≤ r.b*(m.2+v.2)+r.l

structure Model (r : Data) (m : Plane) : Prop extends r.Ready where
  high : 0 < m.2
  zero : vel r.p.make m = 0
  det : 0 < Chambers.det r.p.make m
  trace : 0 < tr r.p.make m
  point : r.V m (0,1) < 0
  rota : ∀ v ≠ 0, 0 < wedge v (act (jac r.p.make m) v)
  stop : ∀ v ≠ 0, 0 < m.2+v.2 → lateral r m v → ∀ a : ℝ, vel r.p.make (m+v) = a • v → a < 0
  sole : ∀ q, 0 ≤ q.2 → vel r.p.make q = 0 → q=m

structure Base (r : Data) (m : Plane) (f : Coeff) : Prop extends View r m f where
  model : Model r m

namespace Base
variable (h : Base r m f)
include h

theorem source : vel f 0 = 0 ∧ 0 < det f 0 ∧ 0 < tr f 0 := by
  have he := h.push.eigenvalues m
  have ht := h.push.forward m
  simp only [act_id,add_neg_cancel,h.model.zero] at ht he
  exact ⟨ht,he.2.symm ▸ h.model.det,he.1.symm ▸ h.model.trace⟩

theorem rotor : Rotor f := by
  refine ⟨h.source.1,fun v hv => ?_⟩
  have he := congrArg (fun A => act A v) (h.push.derivative m)
  rw [act_id,add_neg_cancel,act_comp,act_comp,act_id,act_id] at he
  rw [initial,he]
  exact h.model.rota v hv

theorem speed (v : Plane) : vel f v = vel r.p.make (m+v) := by
  have ht := h.push.forward (m+v)
  rw [act_id,act_id,show m+v+ -m=v by abel] at ht
  exact ht

theorem lateral' {u : Space} (hw : 0 < u.2) (hy : 0 < Y m u) (hb : r.V m u ≤ 0) :
    lateral r m (affine u) := by
  have hu := h.toView.left hy hb
  have he : r.rail m u = u.2*(m.1+(affine u).1-(r.b*(m.2+(affine u).2)+r.l)) := by
    unfold Data.rail X Y affine; field_simp; ring
  rw [he] at hu
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hu hw)

theorem rotates (hz : Trajectory f z)
    (hw : 0 < (z 0).2) (hy : 0 < Y m (z 0))
    (hv : r.V m (z 0) ≤ 0) (ha : 0 < spin f (affine (z 0))) (t : ℝ) (ht : 0 ≤ t) :
    0 < spin f (affine (z t)) := by
  rcases ht.eq_or_lt with rfl|ht
  · exact ha
  let A := fun u => spin f (affine (z u))
  have hd : Differentiable ℝ A := by
    have hh : Differentiable ℝ (spin f) := by unfold spin vel hom wedge; fun_prop
    intro u; exact hh.differentiableAt.comp u (hz.affine_rate (hz.height_pos hw u).ne').differentiableAt
  apply FourCycles.Excursion.upcross (f:=A) ht (fun t _ => hd t) _ ha.le
  intro u hu he
  have hw' := hz.height_pos hw u
  have hmov := hz.affine_moving hw'.ne'
  have hn : affine (z u) ≠ 0 := fun he => hmov (he.symm ▸ h.rotor.base)
  obtain ⟨a,hr⟩ := Equator.proportional hn he
  have hu' := h.toView.upper hz hw hy u hu.1
  have hl := h.lateral' hw' hu' (h.toView.confine hz hw hy hv u hu.1)
  have hk := h.model.stop _ hn ((above_iff hw').mp hu') hl a ((h.speed _).symm.trans hr)
  change 0 < deriv (fun v => spin f (affine (z v))) u
  rw [(spin_d h.rotor hz hw' he hr).deriv]
  exact neg_pos.mpr (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hw' hk) (h.rotor.rot _ hn))

theorem launch : ∃ z, Trajectory f z ∧ 0 < (z 0).2 ∧ 0 < Y m (z 0) ∧ r.V m (z 0) ≤ 0 ∧ 0 < spin f (affine (z 0)) := by
  let q : Plane := (-1,0)
  have hp : 0 < spin f q := by
    have ha : ang r.p.make q = 0 := by simp [q,ang,hom,Offset.Raw.make]
    rw [h.rotor.total,h.toView.angle,ha,add_zero]
    exact h.rotor.rot _ (by intro he; simpa [q] using congrArg Prod.fst he)
  obtain ⟨z,hz,hz'⟩ := Solution.complete f (up_disk q)
  have hw : 0 < (z 0).2 := by rw [hz]; exact up_pos _
  have he : affine (z 0) = q := by rw [hz,affine_up]
  have hm : compact f (z 0) ≠ 0 := by
    intro ht
    have hv := (finite_zero hw.ne' ht).2
    rw [he] at hv
    exact spin_move hp hv
  have hh : r.V m (z 0) ≤ 0 := by
    have hx : (z 0).1.1=-(z 0).2 := by
      have h' := congrArg Prod.fst he
      unfold affine q at h'; dsimp at h'; field_simp at h'; linarith
    have hy : (z 0).1.2=0 := by
      have h' := congrArg Prod.snd he
      unfold affine q at h'; dsimp at h'; field_simp at h'; linarith
    have hv : r.V m (z 0) = (z 0).2^2 * (r.V m (0,1)-m.2) := by
      simp [Data.V,Data.rail,X,Y,hx,hy]; ring
    rw [hv]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr (h.model.point.le.trans h.model.high.le))
  exact ⟨z,hz'.trajectory hm,hw,(above_iff hw).mpr (by simpa [he,q] using h.model.high),hh,he.symm ▸ hp⟩

end Base
end Chambers.Fence
