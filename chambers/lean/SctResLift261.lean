import SctRes261
import SctTrapped261

/-! The resonant field expressed as a marked shear.
    The inverse formulas are continuous up to the weak endpoint. -/
open Set
noncomputable section
namespace Chambers.Sct
open Chambers.Affine
open Wheel (peg Rotor surj_frame frame_zeros)
open Node.Elliptic (Sole Trap)

theorem lead_push {f g : Coeff} {M : Matrix2} {u : Plane} (hp : Pushes M u f g)
    (hl : LeadingRegular f) : LeadingRegular g := by
  intro p hq h₀
  have hh := hp.inverse.boundary p
  rw [h₀,act_zero] at hh
  apply hl _ _ hh
  intro he;exact hq (by rw [←act_inv M p hp.nonsingular,he,act_zero])

theorem sole_move {f g : Coeff} {M : Matrix2} (hp : Pushes M 0 f g) (hs : Sole f) : Sole g := by
  refine ⟨by simpa [act_zero,hs.1] using hp.forward 0,?_,?_⟩
  · have := (hp.eigenvalues 0).2
    rw [act_zero,add_zero] at this
    exact hs.2.1.trans_eq this.symm
  intro q hq hn
  obtain ⟨r,rfl⟩ := surj_frame hp q
  rw [(hp.eigenvalues _).2]
  exact hs.2.2 _ ((frame_zeros hp r).mp hq) (fun he => hn (by simp [he,act_zero]))

namespace Base
variable (P : Base)
def rate := 1+P.z^2-P.d*P.z
def V : Coeff := ![0,P.z-P.d,-1,P.w,P.d-2*P.z,1,0,P.rate,-P.z,0,P.k,P.z]
def view : View := (P.V,(0,1))
def elapsed := -P.d/(1+P.z^2)
def sizeR := 1+P.elapsed*P.z
def fromR := P.view.out

theorem pegA : act P.A (peg 1)=(0,1) := by simp [peg,A,act]

variable {P}
namespace Resonant
variable (h : P.Resonant)
include h

theorem shear : Pushes P.A 0 P.R P.V := by
  apply Binest.push_vel P.detA.ne'
  intro p
  rw [add_zero]
  have he := h.zero
  unfold cubic at he
  apply Prod.ext <;> simp [V,R,rate,e,A,k,w,act,vel,hom]
  · ring
  linear_combination -p.2^2*he

theorem forward : 0<P.rate := by
  unfold rate
  linarith only [mul_nonpos_of_nonpos_of_nonneg h.time h.pos.le,sq_nonneg P.z]

theorem viewed : P.view.Valid := by
  have hz : vel P.V (0,1)=0 := by simpa only [P.pegA,add_zero,P.otherR.1,act_zero] using h.shear.forward (peg 1)
  refine ⟨sole_move h.shear h.sole,lead_push h.shear h.lead,rfl,h.forward,h.width,h.middle,one_pos,hz,?_,?_⟩
  · simpa [View.gain,View.f,View.u,view,V] using h.pos
  intro p hp
  obtain ⟨u,rfl⟩ := surj_frame h.shear p
  rcases h.all _ ((frame_zeros h.shear _).mp hp) with he|he
  · left;rw [he,act_zero,add_zero]
  right;rw [he,P.pegA,add_zero];rfl

theorem time_pos : 0≤P.elapsed := div_nonneg (neg_nonneg.mpr h.time) (by positivity)
theorem size_pos : 0<P.sizeR := by unfold sizeR;have:=h.time_pos;have:=h.pos;positivity
theorem unit : P.view.c=1 := by
  have he := (h.shear.eigenvalues 0).2
  rw [act_zero,add_zero,P.markR.2.2] at he
  rw [View.c,SecWeak.clock,View.ratio,show P.view.f=P.V from rfl,he];norm_num

theorem middle_eq : P.fromR.z=P.z := by
  change P.view.c*P.view.gain=P.z
  rw [h.unit];simp [View.gain,view,View.u,View.f,V]

theorem lifted : P.fromR.Valid := h.viewed.valid

theorem trans : Pushes (compose (inv P.view.J) P.A) 0 P.R (P.fromR.F 0 P.view.t) := by
  have hv := h.viewed.strong
  rw [h.unit,one_smul] at hv
  simpa only [act_zero,add_zero,fromR] using h.shear.comp hv

theorem when : P.view.t=P.elapsed := by
  have he := (h.trans.eigenvalues 0).1
  rw [act_zero,add_zero,P.markR.2.1,mark,h.middle_eq] at he
  apply (eq_div_iff (show 1+P.z^2≠0 by positivity)).mpr
  linarith only [he]

theorem peg_eq : act (compose (inv P.view.J) P.A) (peg 1)=peg 1 := by
  have he : act P.view.J (peg 1)=(0,1) := by simp [act,peg,View.other,view,View.u]
  rw [act_comp,P.pegA,←he,inv_act _ _ h.viewed.frame.2.1.ne']

theorem other_eq : tr (P.fromR.F 0 P.view.t) (peg 1)=0 := by
  simpa only [h.peg_eq,add_zero,P.otherR.2.1] using (h.trans.eigenvalues (peg 1)).1

theorem relation : P.fromR.d= -P.elapsed*(1+P.fromR.k+P.z^2) := by
  have he := h.other_eq
  rw [flow,h.middle_eq,h.when] at he
  linarith only [he]

theorem wide : P.view.width*P.sizeR=1 := by
  have he := h.viewed.frame_act (0,1)
  have ht := congrArg Prod.fst he
  have hv : P.view.J.2=act (jac P.view.back 0) (0,1) := by
    change act (jac (P.view.c • P.view.back) 0) _=_
    rw [h.unit,one_smul];rfl
  simp only [act,hv] at ht
  rw [View.back,Node.jac_left] at ht
  simp [act,compose,View.shear,jac,show P.view.f=P.V from rfl,
    show P.view.u=(0,1) from rfl,V] at ht
  have ha := h.viewed.at_time
  change P.view.t*P.view.width=P.view.speed*1 at ha
  rw [h.when] at ha
  unfold sizeR
  linear_combination P.z*ha+ht

theorem widths : P.fromR.w*P.sizeR=P.w ∧ P.fromR.k*P.sizeR=P.k := by
  obtain ⟨_,hv,hk⟩ := h.viewed.roots
  rw [h.unit,one_mul] at hv hk
  change P.fromR.w=P.view.width*P.w at hv
  change P.fromR.k=P.view.width*P.k at hk
  rw [hv,hk,mul_right_comm P.view.width P.w,mul_right_comm P.view.width P.k,h.wide,one_mul,one_mul]
  exact ⟨rfl,rfl⟩

end Resonant
end Base
end Chambers.Sct
