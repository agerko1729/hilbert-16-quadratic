import SctView261

/-! Secant reconstruction and strong shear conjugacy. -/
open Set
noncomputable section
namespace Chambers.Sct.View
open Chambers.Affine
def width (r : View) := -r.J.2.1-r.z*r.u.1
variable {r : View}
namespace Valid
variable (h : r.Valid)
include h

theorem height_eq : r.H=r.width*r.u.2 := by
  unfold H determinant wedge width
  rw [r.other,h.line];ring

theorem wide : 0<r.width := pos_of_mul_pos_left (h.height_eq ▸ h.frame.2.1) h.top.le

theorem frame_act (p : Plane) :
    act r.J p=(r.u.1*(p.1-r.z*p.2)-r.width*p.2,r.u.2*(p.1-r.z*p.2)) := by
  unfold act width;rw [r.other,h.line];ext <;> simp <;> ring

theorem maps (t : ℝ) : act r.J (r.z+t,1)=(t*r.u.1-r.width,t*r.u.2) := by
  rw [h.frame_act];ext <;> simp <;> ring

theorem leading (p : Plane) :
    act r.J (hom r.out.W p 0)=r.c • act (shear (-r.speed)) (hom r.f (act r.J p) 0) := by
  have hh := h.push.boundary (act r.J p)
  rw [inv_act _ _ h.frame.2.1.ne',smul_hom,back,SaddleForm.left_spec] at hh
  rw [hh,act_inv _ _ h.frame.2.1.ne']

theorem roots : r.out.cubic r.out.z=0 ∧ r.out.w=r.c*r.width*r.f 3 ∧ r.out.k=r.c*r.width*r.f 10 := by
  have e : r.out.z=r.z := rfl
  have eq (t : ℝ) := h.leading (r.z+t,1)
  simp only [h.maps,h.frame_act] at eq
  have hv := congrArg Prod.snd (eq 0)
  simp [Base.W,SecWeak.S,act,shear,hom,h.level] at hv
  have hz : r.out.cubic r.out.z=0 := by
    rw [e];unfold Base.cubic
    linear_combination hv.resolve_left h.top.ne'
  refine ⟨hz,?_,?_⟩
  · have he := congrArg Prod.fst (eq 0)
    simp [Base.W,SecWeak.S,act,shear,hom,h.level] at he
    apply mul_left_cancel₀ h.wide.ne'
    unfold Base.cubic at hz
    unfold Base.w
    rw [e] at hz ⊢
    linear_combination he-r.u.1*hz
  have he := congrArg Prod.snd (eq 1)
  have he' := congrArg Prod.snd (eq (-1))
  simp [Base.W,SecWeak.S,act,shear,hom,h.level] at he he'
  apply mul_left_cancel₀ h.top.ne'
  unfold Base.k;rw [e]
  linear_combination (he'-he)/2

theorem valid : r.out.Valid := by
  refine ⟨h.frame.2.2.1,h.roots.1,?_,mul_pos h.frame.1 h.tail⟩
  rw [h.roots.2.1,h.roots.2.2]
  exact mul_lt_mul_of_pos_left h.order (mul_pos h.frame.1 h.wide)

theorem at_time : r.t*r.width=r.speed*r.u.2 := by
  rw [t,h.height_eq];field_simp [h.wide.ne',h.top.ne']

theorem commute (p : Plane) :
    act r.J (act (r.out.B 0 r.t) p)=act (shear r.speed) (act r.J p) := by
  rw [h.frame_act,h.frame_act,Base.B,show r.out.z=r.z from rfl]
  ext <;> simp [act,shear]
  · linear_combination (p.1-r.z*p.2)*h.at_time
  left;ring

theorem strong : Pushes (inv r.J) 0 (r.c • r.f) (r.out.F 0 r.t) := by
  apply Binest.push_vel (det_inv_pos h.frame.2.1).ne'
  intro p
  rw [Base.F,SaddleForm.vel_left,h.push.forward]
  have hb : vel (r.c • r.back) p=act (shear (-r.speed)) (vel (r.c • r.f) p) := by
    unfold vel;rw [smul_hom,smul_hom,back,SaddleForm.left_spec,act_scale]
  have e := h.commute (act (inv r.J) (vel (r.c • r.back) p))
  rw [act_inv _ _ h.frame.2.1.ne',hb,show ∀ p, act (shear r.speed) (act (shear (-r.speed)) p)=p by
    intro p;ext <;> simp [act,shear]] at e
  have he := congrArg (act (inv r.J)) e
  rw [inv_act _ _ h.frame.2.1.ne'] at he
  rw [hb];exact he

theorem live (ht : 0<tr r.f 0) (hf : (tr r.f 0)^2<4*det r.f 0) : r.t∈Ioo 0 (r.out.stop 0) := by
  have hr := h.strong.eigenvalues 0
  rw [act_zero,add_zero,smul_tr,smul_det] at hr
  have he := r.out.test 0 r.t
  rw [hr.1,hr.2] at he
  refine ⟨div_pos (mul_pos (div_pos ht h.mark) (sq_pos_of_pos h.top)) h.frame.2.1,?_⟩
  apply (lt_div_iff₀ (h.valid.length 0)).mpr
  nlinarith only [he,mul_pos (sq_pos_of_pos h.frame.1) (sub_pos.mpr hf)]

end Valid
end Chambers.Sct.View
