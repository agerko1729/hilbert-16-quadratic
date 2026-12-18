import CrowdInjectView261
/-! Inversion of the recentering at an arbitrary positive
angle in the focus interval. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd.Inject
open Chambers.Affine Wheel SecPair.Base
variable {P : SecPair.Base} {t : ℝ} (w : Lobe P)
include w
theorem invert (z : ℝ) :
    let h:=scale P (-z)
    let Q:=next P (-z)
    scale Q (z/h)=1/h ∧ next Q (z/h)=P := by
  let h:=scale P (-z)
  let Q:=next P (-z)
  let c:=z/h
  have hp : 0<h := scale_pos w _
  have hn := hp.ne'
  have he : h^2=1-P.x*z+P.u*z^2 := by
    simpa only [h,neg_sq,mul_neg,sub_eq_add_neg] using scale_eq w (-z)
  have hu : Q.u=P.u := rfl
  have ha : Q.a=P.a := aval ..
  have hx : Q.x=(P.x-2*P.u*z)/h := by simp only [Q,xval,h,mul_neg,sub_eq_add_neg]
  have hr : Q.r=(P.r-(1-P.a)*z)/h := by simp only [Q,rval,h,mul_neg,sub_eq_add_neg]
  have hd : scale Q c=1/h := by
    have hh : (scale Q c)^2=(1/h)^2 := by
      rw [scale_eq (lifted w (-z)),hx,hu]
      unfold c;field_simp
      linarith only [he]
    have hb : 0<scale Q c := scale_pos (lifted w (-z)) c
    nlinarith only [hh,hb,one_div_pos.mpr hp]
  refine ⟨hd,?_⟩
  change next Q c=P
  rw [next,hd,hx,hr,hu,ha]
  have hm (a b : ℝ) : ((a-b*z)/h+b*c)/(1/h)=a := by unfold c;field_simp;ring
  rw [hm,hm,make_self]

theorem extract (ht : t∈w.path.interval) :
    ∃ (Q : SecPair.Base) (c : ℝ),Lobe Q ∧ 0<c ∧ next Q c=P ∧ rate Q c 0=t := by
  let z:=t/rail P t
  let h:=scale P (-z)
  let Q:=next P (-z)
  let c:=z/h
  have hn : 0<rail P t := rail_pos w ht
  have hp : 0<h := scale_pos w _
  have hc : 0<c := div_pos (div_pos ht.1 hn) hp
  obtain ⟨hd,he⟩ := invert w z
  have hd : scale Q c=1/h := hd
  have he : next Q c=P := he
  refine ⟨Q,c,lifted w _,hc,he,?_⟩
  have hz : z*rail P t=t := div_mul_cancel₀ _ hn.ne'
  have hb : c*h=z := div_mul_cancel₀ _ hp.ne'
  have hr : c=t*cost Q c 0 := by
    apply mul_right_cancel₀ hp.ne'
    simp only [cost,rail,sub_zero,zero_mul,zero_div,add_zero,mul_one,zero_add,he,hd]
    unfold rail at hz
    linear_combination hz + (1-t+t*P.x/2)*hb - t*one_div_mul_cancel hp.ne'
  unfold rate
  apply (div_eq_iff (gain_cost (lifted w _) hc).ne').mpr
  simpa only [rail,sub_zero,zero_mul,zero_div,add_zero,mul_one,zero_add] using hr
end Chambers.Fence.Crowd.Inject
