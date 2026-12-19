import HingeShear261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
variable {d t s k l h:ℝ}
def root (f:Coeff) (b:ℝ):=(tr f pole+b*Real.sqrt (tr f pole^2-4*det f pole))/2
def vec (f:Coeff) (b:ℝ):Plane:=(root f b-(jac f pole).2.2,(jac f pole).1.2)
def leg (f:Coeff) (b d t:ℝ):=slide f (vec f b) d t
theorem roots (he:det f pole<0) (hb:k^2=1):
    root f k*root f (-k)=det f pole ∧ root f k+root f (-k)=tr f pole:=by
  have hd:=Real.sq_sqrt (show 0≤tr f pole^2-4*det f pole by linarith only [he,sq_nonneg (tr f pole)])
  unfold root
  constructor
  · linear_combination -hd/4-(Real.sqrt (tr f pole^2-4*det f pole))^2*hb/4
  ring
theorem signs (h:Land f):0<root f 1 ∧ root f (-1)<0:=by
  have hp:0<root f 1:=by
    unfold root;have hh:=h.hot.2.2.1;positivity
  exact ⟨hp,neg_of_mul_neg_right (((roots h.hot.2.1 (by norm_num: (1:ℝ)^2=1)).1).trans_lt h.hot.2.1) hp.le⟩
theorem vec_ne (h:Axis f) (b:ℝ):vec f b≠0:=by
  intro he
  have hh:=congrArg Prod.snd he
  have hz:=congrArg Prod.snd h.zero
  have ho:=congrArg Prod.snd h.2.1
  have hv:=h.2.2
  simp [vec,jac,pole,vel,hom] at hh hz ho hv
  linarith only [hh,hz,ho,hv]
theorem dual (h:Land f) (hb:k^2=1) (u:Plane):
    wedge (vec f k) (act (jac f pole) u)=root f (-k)*wedge (vec f k) u:=by
  obtain ⟨ha,hc⟩:=roots h.hot.2.1 hb
  rw [←determinant_jac] at ha
  rw [←trace_jac] at hc
  unfold vec determinant trace wedge act at *
  dsimp only at *
  linear_combination (((jac f pole).1.2*u.1+(jac f pole).2.2*u.2))*hc-u.2*ha
theorem edge_rate (h:Land f) (hb:k^2=1) (w:Plane):
    spin (leg f k 0 t) pole w=spin f pole w-t*root f (-k)*(wedge (vec f k) w)^2:=by
  have he:=dual h hb w
  unfold spin leg slide;rw [Node.jac_left,act_comp]
  unfold shear wedge act at *
  dsimp only at *
  linear_combination -t*((vec f k).1*w.2-(vec f k).2*w.1)*he
theorem pole_tr (h:Land f) (hb:k^2=1) (t:ℝ):tr (leg f k 0 t) pole=tr f pole:=by
  have hk:spin f pole (vec f k)=0:=by
    unfold spin;rw [dual h hb,Wheel.wedge_fixed,mul_zero]
  simp [leg,tr_eq,rate,hk]
theorem leg_cont {X:Type*} [TopologicalSpace X] {f:X→Coeff} {d t:X→ℝ}
    (hf:Continuous f) (k:ℝ) (hd:Continuous d) (ht:Continuous t):Continuous (fun x=>leg (f x) k (d x) (t x)):=by
  apply slide_cont hf _ hd ht
  unfold vec root tr det jac;fun_prop
theorem Land.keep (h:Land f) (hb:k^2=1) (ht:t*root f (-k)≤0):eligible (leg f k 0 t) 0 pole:=by
  have hj:=h.hot.eligible h.room h.direct
  refine ⟨persists h.hot.1 _ _ _,(det_flat ..).trans_lt hj.2.1,hj.2.2.1.trans_eq (pole_tr h hb _).symm,?_⟩
  intro w hw hp hm
  change w∈zeros (leftPair _ _) at hw
  rw [Node.left_zeros (regular _ le_rfl _).ne'] at hw
  unfold atEdge;rw [edge_rate h hb]
  exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg ht (sq_nonneg _)).trans_lt (hj.2.2.2 _ hw hp hm))

end Chambers.Hinge
