import CrowdInject261
/-! Exact push of the modified field to its new angle. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd.Inject
open Chambers.Affine Wheel SecPair.Base
variable {P : SecPair.Base} {c t : ℝ}
def changeV (P : SecPair.Base) (c : ℝ) (p : Plane) := (scale P c*p.1,c*p.1+p.2)
theorem bare (P : SecPair.Base) : P.W=boost P 0 := by
  ext i;fin_cases i <;> simp [W,SecWeak.S,boost,d,SecPair.Base.h,SecWeak.H];ring
variable (w : Lobe P)
include w
theorem direct (c : ℝ) : 0<determinant (lift P c) := by simpa [determinant,wedge,lift] using scale_pos w c
theorem matrix (c : ℝ) (p : Plane) (z : ℝ) :
    hom (next P c).W (act (lift P c) p) z=changeV P c (hom (boost P c) p z) := by
  have hr : (next P c).r*scale P c=P.r+(1-P.a)*c := div_mul_cancel₀ _ (scale_pos w c).ne'
  have hx : (next P c).x*scale P c=P.x+2*P.u*c := div_mul_cancel₀ _ (scale_pos w c).ne'
  have hh := scale_eq w c
  rw [bare]
  ext
  · simp [hom,act,changeV,boost,lift,aval,uval]
    linear_combination -P.u*p.2^2*scale P c*hr
  simp [hom,act,changeV,boost,lift,aval,uval]
  rw [vval (next P c),aval,uval,vval P]
  unfold d
  linear_combination (p.1+c*P.u*p.2)*p.2*(hx+hr) -
    p.2^2*((P.a+P.u-1)*hh+(next P c).r*scale P c*hx+(P.x+2*c*P.u)*hr)

theorem angle (hc : 0≤c) (ht : t∈Ioo 0 P.stop) (p : Plane) :
    cost P c t • act ((next P c).B (rate P c t)) (changeV P c p)=act (lift P c) (act (P.B t) p) := by
  let Q:=next P c
  let E:=t+c*rail P t
  let k:=cost P c t
  let v:=rate P c t
  let h:=scale P c
  have hv : k*v=E := mul_div_cancel₀ _ (cost_pos w hc ht).ne'
  have hk : k=h*rail P t+(1-Q.x/2)*E := rfl
  have he : Q.x*h=P.x+2*P.u*c := div_mul_cancel₀ _ (scale_pos w c).ne'
  have hh := scale_eq w c
  change k • act (Q.B v) (changeV P c p)=_
  ext
  · simp [act,B,changeV,lift,show Q.u=P.u from rfl]
    unfold E h rail at *
    linear_combination ((-1-Q.x/2)*scale P c*p.1+P.u*(c*p.1+p.2))*hv +
      (scale P c*p.1)*hk - p.1*(t+c*(1-t+t*P.x/2))*he + p.1*(1-t+t*P.x/2)*hh
  simp [act,B,changeV,lift]
  unfold E h rail at *
  linear_combination (-scale P c*p.1+(Q.x/2-1)*(c*p.1+p.2))*hv + (c*p.1+p.2)*hk

theorem push (hc : 0≤c) (ht : t∈Ioo 0 P.stop) :
    Pushes (lift P c) 0 (raised P c t) (cost P c t • (next P c).F (rate P c t)) := by
  refine ⟨(direct w c).ne',?_⟩
  rintro ⟨p,z⟩
  change hom _ (act (lift P c) p+z • 0) z=act (lift P c) (hom _ p z)
  rw [smul_zero,add_zero,smul_hom,F,raised,SaddleForm.left_spec,SaddleForm.left_spec,matrix w]
  exact angle w hc ht _
theorem flow_eq (hc : 0≤c) (ht : t∈Ioo 0 P.stop) :
    cost P c t*tr ((next P c).F (rate P c t)) (Wheel.peg 1)=tr (raised P c t) (Wheel.peg 1) := by
  have hh := ((push w hc ht).eigenvalues (Wheel.peg 1)).1
  rwa [add_zero,show act (lift P c) (Wheel.peg 1)=Wheel.peg 1 by simp [act,lift,Wheel.peg],smul_tr] at hh
end Chambers.Fence.Crowd.Inject
