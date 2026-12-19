import PorticoLake261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
open Compass (rate)
open Hinge.Pier (jac_smul)
variable {M:Matrix2} {m:Plane} {s:ℝ} {u:Data}
lemma rate_eq:rate f v=tr f (v+m)-tr f m:=by unfold rate tr;simp;ring
lemma rate_push (h:Pushes M m f g) (v:Plane):rate g (act M v)=rate f v:=by
  have he:tr g m=tr f 0:=by simpa only [act_zero,zero_add] using (h.eigenvalues 0).1
  rw [rate_eq (m:=m),(h.eigenvalues v).1,he];rfl
def numerator (f:Coeff) (m v:Plane):=rate f (det f m • hom f v 0+hom f (act (jac f m) v) 0)
def weight (f:Coeff) (m v:Plane):=det f m*(rate f v)^2+(rate f (act (jac f m) v))^2
def flame (f:Coeff) (m v:Plane):=rate f (act (jac f m) (hom f v 0))
lemma gradients (h:Pushes M m f g) (v:Plane):
    numerator g m (act M v)=numerator f 0 v ∧ weight g m (act M v)=weight f 0 v ∧
    flame g m (act M v)=flame f 0 v:=by
  have he:det g m=det f 0:=by simpa only [act_zero,zero_add] using (h.eigenvalues 0).2
  have hd (v:Plane):act (jac g m) (act M v)=act M (act (jac f 0) v):=by
    simpa only [act_zero,zero_add] using Hinge.Pier.derivative h 0 v
  unfold numerator weight flame
  simp only [he,hd,h.boundary,←act_scale,←act_add,rate_push h,and_self]
lemma rate_model:rate (s • Data.model u) v=s*v.2:=by simp [rate,smul_tr]
lemma model_gradients (s:ℝ) (u:Data) (v:Plane):numerator (s • Data.model u) 0 v=
    -Data.heat u*weight (s • Data.model u) 0 v:=by
  unfold numerator weight
  simp only [smul_det,Data.det0,jac_smul,smul_hom,rate_model,pivot,Data.heat_eq]
  simp [hom,Data.model,perp];ring
lemma Frame.measure (h:Frame u f m) (v:Plane):numerator f m v= -Data.heat u*weight f m v:=by
  obtain ⟨M,s,hd,hs,h⟩:=h
  let w:=act (inv M) v
  have he:act M w=v:=act_inv _ _ hd.ne'
  obtain ⟨hn,hw,_⟩:=gradients h w
  rw [←he,hn,hw];exact model_gradients ..
lemma Frame.warm (h:Frame u f m) (hz:rate f v=0) (hh:0<flame f m v):0<Data.a u:=by
  obtain ⟨M,s,hd,hs,h⟩:=h
  let w:=act (inv M) v
  have he:act M w=v:=act_inv _ _ hd.ne'
  rw [←he,rate_push h,rate_model] at hz
  have hy:w.2=0:=(mul_eq_zero.mp hz).resolve_left hs.ne'
  have hg:flame (s • Data.model u) 0 w=(s^3*w.1^2)*Data.a u:=by
    unfold flame;rw [rate_model,jac_smul,pivot,smul_hom]
    simp [hom,Data.model,perp,hy];ring
  rw [←he,(gradients h w).2.2,hg] at hh
  exact pos_of_mul_pos_right hh (by positivity)

end Chambers.Portico
