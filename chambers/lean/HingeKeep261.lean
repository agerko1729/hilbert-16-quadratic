import HingeVector261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
variable {d t s k l h:ℝ}
theorem fixed_spin (f:Coeff) (v:Plane) (t:ℝ) (z:Plane):spin (slide f v 0 t) z v=spin f z v:=by
  unfold spin slide;rw [Node.jac_left,act_comp]
  simp [wedge,shear,act];ring
def rangeF (f:Coeff):=2*Real.sqrt (det f 0)
theorem sizesF (h:Land f):0<rangeF f ∧ rangeF f^2=4*det f 0 ∧ tr f 0<rangeF f:=by
  have h₁:0<rangeF f:=mul_pos (by norm_num) (Real.sqrt_pos.mpr h.room.det)
  have h₂:rangeF f^2=4*det f 0:=by unfold rangeF;rw [mul_pow,Real.sq_sqrt h.room.det.le];norm_num
  have h₃:=h.axis.1.2
  rw [field_trace,field_det,←h₂] at h₃
  exact ⟨h₁,h₂,by nlinarith only [h₁,h₃]⟩
theorem axis (h:Land f) (ht:0≤tr (leg f k 0 t) 0) (hu:tr (leg f k 0 t) 0<rangeF f):Axis (leg f k 0 t):=by
  have he:=persists h.axis.zero (vec f k) 0 t
  have hg:(0:Plane)∈(field (leg f k 0 t)).good:=by
    refine ⟨(field_eval ..).trans he,?_⟩
    rw [field_trace,field_det,show det (leg f k 0 t) 0=det f 0 from det_flat ..,←(sizesF h).2.1]
    exact pow_lt_pow_left₀ hu ht (by norm_num)
  have hv:=vec_ne h.axis k
  have h₁:0<spin (leg f k 0 t) 0 (vec f k):=(h.direct _ hv).trans_eq (fixed_spin ..).symm
  exact ⟨hg,persists h.hot.1 _ _ _,pos_of_mul_pos_left ((Wheel.Wash.focus hg).sign hv) h₁.le⟩

theorem still (h:Land f) {I:Set ℝ} (hc:IsPreconnected I) (hz:0∈I) (hk:k^2=1)
    (ht:∀t∈I,t*root f (-k)≤0 ∧ 0≤tr (leg f k 0 t) 0 ∧ tr (leg f k 0 t) 0<rangeF f) (he:t∈I):
    Land (leg f k 0 t):=by
  let P:=leg f k 0
  have ha (s) (hs:s∈I):Axis (P s):=axis h (ht s hs).2.1 (ht s hs).2.2
  have hl (s:ℝ):leadingTag (P s)= -2:=(degree f _ le_rfl _).trans h.low
  have hf (s) (hs:s∈I):eligible (P s) 0 pole:=h.keep hk (ht s hs).1
  have hd (s) (hs:s∈I):Direct (P s) 0:=fun v hv=>
    pos_of_mul_pos_right ((Wheel.Wash.focus (ha s hs).1).sign hv) (ha s hs).2.2.le
  have hP:Continuous P:=leg_cont continuous_const k continuous_const continuous_id
  have hu:Aligned (P 0) pole:=by rw [show P 0=f from base ..];exact h.hot.2.2.2
  have hv:=track hc hP.continuousOn (fun s hs=>⟨hl s,(ha s hs).zero,hd s hs,hf s hs⟩) hz he hu
  exact ⟨hl t,ha _ he,(hf _ he).1,(hf _ he).2.1,(hf _ he).2.2.1,hv⟩

end Chambers.Hinge
