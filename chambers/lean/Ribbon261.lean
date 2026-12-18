import ReciprocalMark261
import GlideImage261

/-! A common system of angular cuts for periodic orbits and
spherical saddle networks, with their distinguished finite focus. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f g : Coeff} {p : Plane} {S : Set Space}

def Ribbon (f : Coeff) (p : Plane) (S : Set Space) :=
  (∃ z T, ClosedOrbit f z T ∧ Round f p (range (affine ∘ z)) ∧ S = range z) ∨
  ∃ N : Network f, N.Pivot p ∧ S = N.support

theorem no_ribbon (ha : ¬badFinite f) (hi : ¬badInfinity f) (he : angularTag f = 3)
    (hc : ∀ p S, ¬Ribbon f p S) : f ∈ U ∧ NoOrbit f := by
  have hv : NoOrbit f := by
    intro z T h
    obtain ⟨p,hp⟩ := round_orbit h
    exact hc _ _ (.inl ⟨_,_,h,hp,rfl⟩)
  refine ⟨(regular_iff _).mpr ?_,hv⟩
  rintro (h|h|⟨z,T,h,_⟩|h)
  · exact ha h
  · exact hi h
  · exact hv _ _ h
  obtain ⟨N⟩ := network_of_circuit h
  obtain ⟨p,hp⟩ := N.pivot_of_three hi (fun p hp hd => ha ⟨p,hp,.inl hd⟩) he
  exact hc _ _ (.inr ⟨N,hp,rfl⟩)

namespace Ribbon
variable {q : Space} (h : Ribbon f p S)
include h

theorem zero : vel f p = 0 := by
  rcases h with ⟨_,_,_,h,_⟩|⟨_,h,_⟩ <;> exact h.zero

theorem focus : tr f p^2 < 4*det f p := by
  rcases h with ⟨_,_,_,h,_⟩|⟨_,h,_⟩ <;> exact h.focus

theorem rot : Node.Focus (jac f p) := by rw [Node.Focus,trace_jac,determinant_jac]; exact h.focus

theorem mem (hq : q ∈ S) : q ∈ disk := by
  rcases h with ⟨_,_,hz,_,rfl⟩|⟨N,_,rfl⟩
  · obtain ⟨t,rfl⟩ := hq
    exact hz.mem t
  exact N.disk_mem hq

theorem weak (hq : q ∈ S) : 0 ≤ Network.sense f p*Sense.speed f p q := by
  rw [←Sense.wedge_speed h.zero]
  rcases h with ⟨z,_,hz,h,rfl⟩|⟨N,h,rfl⟩
  · obtain ⟨t,rfl⟩ := hq
    have hw := hz.interior t
    have he : Sense.vector p (z t) = (z t).2 • (affine (z t)-p) := by
      ext <;> simp [Sense.vector,affine] <;> field_simp
    have ht := h.turns _ (mem_range_self t) (hz.toTrajectory.affine_moving hw.ne')
    rw [he,hom_affine hw.ne']
    simp only [wedge,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,comp_apply] at *
    linarith only [mul_pos (pow_pos hw 3) ht]
  rcases hq with hq|⟨_,_,_,e,t,rfl⟩
  · have hz := (N.isSaddle hq).2.1
    rcases (N.disk_mem (N.knot_mem hq)).2.eq_or_lt with hw|hw
    · have he : q = (q.1,0) := Prod.ext rfl hw.symm
      rw [he] at hz
      simpa [Sense.vector,←hw,ang,wedge] using (show 0 ≤ Network.sense f p*ang f q.1 by rw [angular_zero hz,mul_zero])
    rw [hom_affine hw.ne',(finite_zero hw.ne' hz).2,smul_zero]; simp [wedge]
  exact (h.angular e t).le

theorem ray {v : Plane} (hv : v ≠ 0) :
    ∃ q ∈ S, ∃ t > (0:ℝ), Sense.vector p q = t • v := by
  rcases h with ⟨z,_,hz,h,rfl⟩|⟨_,h,rfl⟩
  · obtain ⟨t,ht,s,he⟩ := h.covers hv
    have hw := hz.interior s
    refine ⟨z s,mem_range_self _,(z s).2*t,mul_pos hw ht,?_⟩
    change affine (z s) = p+t • v at he
    have hh : Sense.vector p (z s) = (z s).2 • (affine (z s)-p) := by
      ext <;> simp [Sense.vector,affine] <;> field_simp
    rw [hh,he,add_sub_cancel_left,smul_smul]
  exact h.ray hv

theorem side (hf : Chart.Rect f) (ha : f 6 ≠ 0) (hk : 1 < f 3) (hq : q ∈ S) :
    0 < p.2*q.1.2 := by
  rcases h with ⟨z,_,hz,h,rfl⟩|⟨_,h,rfl⟩
  · obtain ⟨t,rfl⟩ := hq
    obtain ⟨r,hr,u,hu⟩ := h.covers (v:=(1,0)) (by simp)
    have hh : (z u).1.2 = p.2*(z u).2 := by
      apply (div_eq_iff (hz.interior u).ne').mp
      simpa [affine] using congrArg Prod.snd hu
    have ht := Chart.Gain.orbit_side hf ha hz u t
    unfold Chart.Gain.Y at ht
    rw [hh,mul_right_comm] at ht
    exact pos_of_mul_pos_left ht (hz.interior u).le
  exact Chart.Gain.network_mark h (Chart.Gain.sided hf ha hk) hq

theorem frame {M : Matrix2} {u : Plane} (hp : Pushes M u f g)
    (ho : act M p+u=0) (hs : 0 < determinant M*Network.sense f p) :
    ∃ K, Framed g K (extFrame M u '' S) := by
  rcases h with ⟨z,_,hz,h,rfl⟩|⟨_,h,rfl⟩
  swap
  · exact framed h hp ho hs
  obtain ⟨hk,_⟩ := h.guard hp ho hs
  let K := planeMap M u '' range (affine ∘ z)
  have ht (v : Plane) (hv : v ≠ 0) : reaches K v := by
    obtain ⟨t,ht,hm,_⟩ := hk.covers _ hv
    exact ⟨t,ht,hm⟩
  refine ⟨K,⟨hk.toRotor,hk.finiteSize.isClosed,hk.nonzero,?_,hk.through,fun v hv => .inl (ht v hv)⟩,
    ?_,fun v hv hn => (hn (ht v hv)).elim⟩
  · rintro q ⟨v,⟨s,rfl⟩,rfl⟩
    left
    have hu (v : Plane) : act M v+u = act M (v-p) := by rw [act_sub,eq_neg_of_add_eq_zero_right ho,sub_eq_add_neg]
    rw [spin,planeMap,hp.forward,hu,act_wedge]
    exact Node.Pair.Patch.sign_cross (k:=Network.sense f p) (by rwa [mul_comm])
      (h.turns _ (mem_range_self s) (hz.toTrajectory.affine_moving (hz.interior _).ne'))
  rintro q ⟨v,⟨s,rfl⟩,rfl⟩
  exact ⟨_,mem_image_of_mem _ (mem_range_self s),hz.interior _,Rail.projected_frame _ (hz.interior s).ne'⟩

end Ribbon
end Chambers.Wheel