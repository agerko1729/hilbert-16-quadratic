import PorticoVine261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Hill
open Data (heat score a b c d model pose Tower H P R)
variable {A B W s r l:ℝ} {u z:Data}
def at' (A B W:ℝ):Data:=((A,B),(-A,(B-1)/2-W))
def fix' (u:Data):=at' (a u) (b u) (heat u)
lemma force (h:score u=0):fix' u=u:=by
  unfold fix' at';rw [Data.heat_eq]
  unfold score at h
  exact Prod.ext rfl (Prod.ext (by change -a u=c u;linarith only [h]) (by change (b u-1)/2-((b u-1)/2-d u)=d u;ring))
lemma flat:score (fix' u)=0:=by unfold score fix' at' a c;ring
lemma warm:heat (fix' u)=heat u:=by rw [Data.heat_eq];unfold fix' at' b d;ring
def speed (A B W:ℝ):=12*A^2+3*B^2-8*B*W-4*B+4*W^2+4*W+1
def alpha (A B W:ℝ):= -A*W*(3*B-4*W-2)
def beta (A W:ℝ):=12*A^2*W
def gamma (A W:ℝ):=A*W*(5*W+1)
def motion (A B W:ℝ):Data:=((alpha A B W,beta A W),(gamma A W-alpha A B W,(beta A W-W*speed A B W)/2))
def rate (A B W:ℝ):=(12*A^2+3*B^2-4*B+4*W^2+1)/4
def terms (A B W:ℝ):Data:=
  ((-A*(12*A^2+3*B^2+6*B*W-3*B-4*W^2-2*W)/2,
    -(12*A^2*B-24*A^2*W-4*A^2+3*B^3-4*B^2+4*B*W^2+B)/4),
    (A*(4*A^2+B^2+2*B*W-B+2*W^2-2*W)/2,(B-2*W-1)*(4*A^2+B^2+2*B*W-B)/4))
def corner (A B:ℝ) (p:Plane):= -1+p.1+(B-1)/2*p.1^2-A*p.1*p.2
def foundation (A B W:ℝ):=corner A B+pose (terms A B W) (rate A B W)
lemma smooth_corner:ContDiff ℝ 1 (corner A B):=by unfold corner;fun_prop
lemma smooth_foundation:ContDiff ℝ 1 (foundation A B W):=smooth_corner.add Data.pose_D
lemma poly_corner:Factor (corner A B):=by
  intro p
  refine ⟨fun q=>(-A*p.1,-1-(B-1)/2*(p.1+q.1)+A*q.2),by fun_prop,fun q=>?_⟩
  simp [wedge,corner];ring
lemma combine {X Y:Plane→ℝ} (hx:Factor X) (hy:Factor Y):Factor (X+Y):=by
  intro p
  obtain ⟨U,hU,hu⟩:=hx p
  obtain ⟨V,hV,hv⟩:=hy p
  refine ⟨U+V,hU.add hV,fun q=>?_⟩
  have he:=hu q;have hf:=hv q
  simp [wedge] at he hf ⊢
  linear_combination he+hf
lemma poly_foundation:Factor (foundation A B W):=combine poly_corner Data.factor
lemma corner_D:fderiv ℝ (corner A B) p q=q.1+(B-1)*p.1*q.1-A*(p.1*q.2+p.2*q.1):=by
  have h:=directional ((smooth_corner (A:=A) (B:=B)).differentiable one_ne_zero p) q
  let F:=affine_start p q
  have X:HasDerivAt (fun t:ℝ=>(p+t • q).1) q.1 0:=F.fst
  have Y:HasDerivAt (fun t:ℝ=>(p+t • q).2) q.2 0:=F.snd
  apply h.unique
  apply (((X.const_add (-1)).fun_add ((X.fun_pow 2).const_mul ((B-1)/2))).fun_sub ((X.const_mul A).fun_mul Y)).congr_deriv
  simp;ring
set_option maxHeartbeats 2600000 in
lemma identity:flux (model (at' A B W)) (Data.delta (motion A B W)) (foundation A B W) p=0:=by
  rw [flux,foundation,fderiv_add (smooth_corner.differentiable one_ne_zero _) (Data.pose_D.differentiable one_ne_zero _),
    add_apply,corner_D,Data.derivative]
  simp [Data.px,Data.py,pose,corner,at',motion,alpha,beta,gamma,speed,rate,terms,
    vel,hom,wedge,tr,model,Data.delta,a,b,c,d];ring
lemma add_flux {X Y:Plane→ℝ} (hx:ContDiff ℝ 1 X) (hy:ContDiff ℝ 1 Y):
    flux f (Data.delta (u+z)) (X+Y) p=flux f (Data.delta u) X p+flux f (Data.delta z) Y p:=by
  unfold flux
  rw [fderiv_add (hx.differentiable one_ne_zero _) (hy.differentiable one_ne_zero _),add_apply]
  simp [Data.delta,vel,hom,wedge,a,b,c,d];ring
end Hill
end Chambers.Portico
