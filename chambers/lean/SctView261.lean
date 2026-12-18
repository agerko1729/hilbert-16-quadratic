import SctPrepare261
import SecLiftNorm261

/-! Secant frame for a field with centered positive
    determinant and the saddle above the mark. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecWeak
open Node.Elliptic Chambers.Affine
theorem raw_at {k : Coeff} (hsole : Sole k) (hr : Wheel.Rotor k) (hil : LeadingRegular k) (htt : tr k 0=0) {p : Plane} (hp : p≠0) (hv : vel k p=0)
    (hall : ∀ x,vel k x=0→x=0∨x=p) :
    0<clock k ∧ 0<determinant (axis k p) ∧ ∃ a b h d,Gap a b h ∧ snap k p=S a b h d := by
  let c := (Real.sqrt (det k 0))⁻¹
  have hc : 0<c := inv_pos.mpr (Real.sqrt_pos.mpr hsole.2.1)
  let w := c • k
  have we (x : Plane) : vel w x=c • vel k x := smul_hom _ _ _ _
  have h₀ : vel w 0=0 := by simp [we,hsole.1]
  have h₁ : vel w p=0 := by simp [we,hv]
  have wt : tr w 0=0 := by rw [show w=c • k from rfl,smul_tr,htt,mul_zero]
  have wd : det w 0=1 := by
    rw [show w=c • k from rfl,smul_det]
    unfold c
    rw [inv_pow,Real.sq_sqrt hsole.2.1.le,inv_mul_cancel₀ hsole.2.1.ne']
  let A : Matrix2 := (p,act (jac w 0) p)
  have hA : 0<determinant A := by
    rw [show determinant A=c*Wheel.initial k p by simp [A,w,determinant,Wheel.initial,act,jac,wedge];ring]
    exact mul_pos hc (hr.rot p hp)
  let M := inv A
  have hM : 0<determinant M := det_inv_pos hA
  let g := change M 0 w
  have he : Pushes M 0 w g := change_spec _ _ _ hM.ne'
  have hx : act M p=(1,0) := by
    rw [show p=act A (1,0) by simp [act,A]]
    exact inv_act _ _ hA.ne'
  have hy : act M (act (jac w 0) p)=(0,1) := by
    rw [show act (jac w 0) p=act A (0,1) by simp [act,A]]
    exact inv_act _ _ hA.ne'
  have hz : vel g 0=0 := by simpa [act_zero,h₀] using he.forward 0
  have hp' : vel g (1,0)=0 := by simpa [hx,h₁,act_zero] using he.forward p
  have hh : act (jac g 0) (1,0)=(0,1) := by
    have e := congrArg (fun B => act B p) (he.derivative 0)
    simpa only [act_zero,add_zero,act_comp,hx,hy] using e
  have ht := he.eigenvalues 0
  rw [act_zero,add_zero,wt,wd] at ht
  obtain ⟨a,b,h,d,hg⟩ := extract hz hp' hh ht.1 ht.2
  have hi : LeadingRegular g := by
    intro q hq hq₀
    have hv := he.inverse.boundary q
    rw [hq₀,act_zero,show w=c • k from rfl,smul_hom,smul_eq_zero] at hv
    apply hil _ _ (hv.resolve_left hc.ne')
    intro hx
    exact hq (by rw [←act_inv M q hM.ne',hx,act_zero])
  have ha : 0<a := by
    have hdet := (he.eigenvalues p).2
    rw [hx,add_zero,hg,(other ..).2.2,show w=c • k from rfl,smul_det] at hdet
    exact neg_neg_iff_pos.mp (hdet.trans_lt (mul_neg_of_pos_of_neg (sq_pos_of_pos hc) (hsole.2.2 p hv hp)))
  have hs (x : Plane) (hv : vel g x=0) : x=0 ∨ x=(1,0) := by
    let y := act (inv M) x
    have hxy : act M y=x := act_inv _ _ hM.ne'
    have hv' : vel w y=0 := by
      rw [←inv_act M (vel w y) hM.ne',←he.forward,hxy,add_zero,hv,act_zero]
    rw [we,smul_eq_zero] at hv'
    rcases hall y (hv'.resolve_left hc.ne') with h|h
    · left;rw [←hxy,h,act_zero]
    right;rw [←hxy,h,hx]
  rw [hg] at hi hs
  exact ⟨hc,hA,a,b,h,d,gap_of_zeros ha hi hs,hg⟩


end Chambers.SecWeak

namespace Chambers.Sct
open Chambers.Affine Node
open Node.Elliptic (Sole)
abbrev View := Coeff×Plane
namespace View
variable (r : View)

def f := r.1
def u := r.2
def speed := tr r.f 0/r.f 7
def shear (s : ℝ) : Matrix2 := ((1,0),(s,1))
def back := leftPair r.f (shear (-r.speed))
def c := SecWeak.clock r.back
def J := SecWeak.axis r.back r.u
def W := SecWeak.snap r.back r.u
def H := determinant r.J
def gain := r.f 10*r.u.1+r.f 11*r.u.2
def z := r.c*r.gain
def t := r.speed*r.u.2^2/r.H
def out : Base := (((1-r.W 4,-r.W 11),(r.W 5+r.W 10,r.W 10)),r.z)

structure Valid : Prop where
  sole : Sole r.f
  lead : LeadingRegular r.f
  level : r.f 9=0
  mark : 0<r.f 7
  east : 0<r.f 3
  order : r.f 3<r.f 10
  top : 0<r.u.2
  saddle : vel r.f r.u=0
  tail : 0<r.gain
  all : ∀ p, vel r.f p=0 → p=0 ∨ p=r.u

theorem det_shear (s : ℝ) : determinant (shear s)=1 := by simp [determinant,wedge,shear]
theorem other : r.J.1=r.u := rfl
theorem ratio (p : Plane) : det r.back p=det r.f p := by
  rw [back,SaddleForm.det_left,det_shear,one_mul]
theorem eqv (p : Plane) : vel r.back p=0 ↔ vel r.f p=0 := by
  change p∈zeros (leftPair r.f (shear (-r.speed))) ↔ p∈zeros r.f
  rw [left_zeros (by rw [det_shear];exact one_ne_zero)]
theorem rise (p : Plane) : tr r.back p=tr r.f p-r.speed*(jac r.f p).1.2 := by
  rw [←trace_jac,←trace_jac,back,jac_left]
  simp [trace,act,shear,compose];ring
variable {r}
namespace Valid
variable (h : r.Valid)
include h
theorem sole_back : Sole r.back := by
  refine ⟨(r.eqv _).mpr h.sole.1,(r.ratio _).symm ▸ h.sole.2.1,?_⟩
  intro p hp hn;rw [r.ratio];exact h.sole.2.2 _ ((r.eqv _).mp hp) hn
theorem zero : tr r.back 0=0 := by
  rw [r.rise,show (jac r.f 0).1.2=r.f 7 by simp [jac],speed,div_mul_cancel₀ _ h.mark.ne',sub_self]
theorem rotor : Wheel.Rotor r.back := by
  have hf : Node.Focus (jac r.back 0) := by
    rw [Node.Focus,trace_jac,determinant_jac,h.zero];linarith only [h.sole_back.2.1]
  have hv : 0<(jac r.back 0).1.2 := by
    rw [back,jac_left];simpa [shear,act,compose,jac] using h.mark
  exact ⟨h.sole_back.1,fun _ hp => pos_of_mul_pos_right (hf.sign hp) hv.le⟩
theorem frame : 0<r.c ∧ 0<r.H ∧ SecWeak.Gap r.out.a r.out.b (-r.out.h) ∧ r.out.W=r.W := by
  have hn : r.u≠0 := fun he => h.top.ne' (congrArg Prod.snd he)
  have hl : LeadingRegular r.back := left_regular (by rw [det_shear];exact one_ne_zero) h.lead
  obtain ⟨hc,hA,a,b,j,d,hg,he⟩ := SecWeak.raw_at h.sole_back h.rotor hl h.zero hn
    ((r.eqv _).mpr h.saddle) (fun x hx => h.all _ ((r.eqv _).mp hx))
  change r.W=SecWeak.S a b j d at he
  have ho : r.out=(((a,b),(-j,-d)),r.z) := by
    simp [out,he,SecWeak.S];ring
  rw [ho,he];simp only [Base.W,Base.a,Base.b,Base.h,Base.d,neg_neg]
  exact ⟨hc,hA,hg,by trivial⟩
theorem push : Pushes (inv r.J) 0 (r.c • r.back) r.out.W := by
  rw [h.frame.2.2.2];exact change_spec _ _ _ (det_inv_pos h.frame.2.1).ne'

theorem line : r.J.2.2= -r.z*r.u.2 := by
  have ha : r.f 6=0 := by simpa [vel,hom] using congrArg Prod.snd h.sole.1
  have he := congrArg Prod.snd h.saddle
  simp [vel,hom,ha,h.level] at he
  change (act (jac (r.c • r.back) 0) r.u).2= -r.z*r.u.2
  have hh : act (jac (r.c • r.back) 0) r.u = r.c • act (jac r.back 0) r.u := by
    ext <;> simp [jac,act] <;> ring
  rw [hh,back,jac_left,act_comp]
  simp [jac,act,shear,z,gain]
  linear_combination r.c*he

end Valid
end View
end Chambers.Sct
