import CrowdDescending261
/-! Secant normalization at a positive source trace. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd.Inject
open Chambers.Affine Wheel SecPair.Base
variable {P : SecPair.Base} {c t : ℝ} (w : Lobe P)
include w

theorem gain_cost (hc : 0<c) : 0<cost P c 0 := by
  have h := lifted w c
  have hr : 0<1-(next P c).x/2 := by nlinarith only [h.definite,h.thin]
  simpa [cost,rail] using add_pos (scale_pos w c) (mul_pos hr hc)

theorem clear_cost (hc : 0<c) (ht : (1+P.u)*c<2) : c<cost P c 0 := by
  have hx : -P.x<1+P.u := by nlinarith only [w.definite,sq_nonneg (1-P.u),w.up]
  have he : (next P c).x*scale P c=P.x+2*P.u*c := div_mul_cancel₀ _ (scale_pos w c).ne'
  apply (mul_lt_mul_iff_of_pos_right (scale_pos w c)).mp
  simp only [cost,rail,sub_zero,zero_mul,zero_div,add_zero,mul_one,zero_add]
  linarith only [scale_eq w c,congrArg (c*·) he,mul_lt_mul_of_pos_right hx hc,ht]

theorem transfer (hc : 0<c) :
    Pushes (lift P c) 0 (boost P c) (cost P c 0 • (next P c).F (rate P c 0)) := by
  let k:=cost P c 0
  let v:=rate P c 0
  let Q:=next P c
  have hk : k=scale P c+(1-Q.x/2)*c := by simp [k,cost,rail,Q]
  have hv : k*v=c := by
    simp only [k,v,rate,rail,sub_zero,zero_mul,zero_div,add_zero,mul_one,zero_add]
    exact mul_div_cancel₀ _ (gain_cost w hc).ne'
  have he : Q.x*scale P c=P.x+2*P.u*c := div_mul_cancel₀ _ (scale_pos w c).ne'
  refine ⟨(direct w c).ne',?_⟩
  rintro ⟨p,z⟩
  change hom _ (act (lift P c) p+z • 0) z=act (lift P c) (hom _ p z)
  rw [smul_zero,add_zero,smul_hom,F,SaddleForm.left_spec,matrix w]
  let y:=hom (boost P c) p z
  change k • act (Q.B v) (changeV P c y)=act (lift P c) y
  ext
  · simp [act,B,changeV,lift,show Q.u=P.u from rfl]
    linear_combination ((-1-Q.x/2)*scale P c*y.1+P.u*(c*y.1+y.2))*hv +
      (scale P c*y.1)*hk - y.1*c*he + y.1*scale_eq w c
  simp [act,B,changeV,lift]
  linear_combination (-scale P c*y.1+(Q.x/2-1)*(c*y.1+y.2))*hv + (c*y.1+y.2)*hk

omit w in
theorem traces (P : SecPair.Base) (c : ℝ) :
    tr (boost P c) 0=(1+P.u)*c ∧ det (boost P c) 0=1 ∧
    tr (boost P c) (Wheel.peg 1)=P.d+(1+P.u)*c := by
  simp [tr,det,boost,Wheel.peg];ring

theorem active (hc : 0<c) (ht : (1+P.u)*c<2) : rate P c 0∈(lifted w c).path.interval := by
  have hk := gain_cost w hc
  have h₁ : 0<rate P c 0 := by simpa [rate,rail] using div_pos hc hk
  have h₂ : rate P c 0<1 := by simpa [rate,rail] using (div_lt_one hk).mpr (clear_cost w hc ht)
  have he := (transfer w hc).eigenvalues 0
  simp only [act_zero,add_zero,smul_tr,smul_det,(traces ..).1,(traces ..).2.1] at he
  refine ⟨h₁,(next P c).earlier h₁ h₂ ?_⟩
  apply (mul_lt_mul_iff_of_pos_left (sq_pos_of_pos hk)).mp
  have hz := mul_pos (add_pos one_pos w.up) hc
  nlinarith only [he.2,congrArg (fun x:ℝ=>x^2) he.1,ht,hz]
theorem small (hc : 0<c) (ht : rate P c 0∈(lifted w c).path.interval) : (1+P.u)*c<2 := by
  have he := (transfer w hc).eigenvalues 0
  simp only [act_zero,add_zero,smul_tr,smul_det,(traces ..).1,(traces ..).2.1] at he
  have hh : tr ((next P c).F (rate P c 0)) 0^2<4*det ((next P c).F (rate P c 0)) 0 :=
    (lifted w c).path.focus _ ht
  nlinarith only [mul_lt_mul_of_pos_left hh (sq_pos_of_pos (gain_cost w hc)),he.2,congrArg (fun x:ℝ=>x^2) he.1]
end Chambers.Fence.Crowd.Inject
