import PorticoPlane261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Rotor
open Data (model)
variable {u:Data} {s:ℝ}
lemma area (v p q:Plane):X v p*Y v q-Y v p*X v q=Affine.sq v*wedge p q:=by
  unfold X Y wedge perp Affine.sq;dsimp;ring
lemma full (u:Data) (p:Plane):act (SaddleForm.matrix (model u) p 0) p=(2:ℝ) • Q u p:=by
  ext <;> simp [SaddleForm.matrix,Q,hom,act] <;> ring
lemma alter (u:Data) (p:Plane):act (SaddleForm.matrix (model u) (perp p) 0) p=M u p:=by
  ext <;> simp [M,SaddleForm.matrix,act] <;> ring
lemma side (hn:v≠0) (hd:D u v=0) (hl:leadingTag (model u)= -2):A u v*E u v<0:=by
  have hj:0<Affine.sq v:=sq_pos hn
  have hh:determinant (SaddleForm.matrix (model u) v 0)*wedge v (perp v)<0:=
    mul_neg_of_neg_of_pos ((SaddleForm.neg_iff _).mp hl _ hn) (by rwa [wedge_perp])
  rw [←act_wedge,full,wedge_scale₁] at hh
  have he:=area v (Q u v) (M u v)
  change A u v*E u v-D u v*B u v=_ at he
  rw [hd,zero_mul,sub_zero] at he
  rw [he]
  exact mul_neg_of_pos_of_neg hj (neg_of_mul_neg_right hh (by norm_num))
lemma opp (hn:v≠0) (hd:H u v=0) (hl:leadingTag (model u)= -2):0<C u v*E u v:=by
  have hj:0<Affine.sq v:=sq_pos hn
  have hq:perp v≠0:=by
    intro he;rw [←wedge_perp,he] at hj;simp [wedge] at hj
  have hh:determinant (SaddleForm.matrix (model u) (perp v) 0)*wedge (perp v) v>0:=
    mul_pos_of_neg_of_neg ((SaddleForm.neg_iff _).mp hl _ hq) (by rw [wedge_flip,wedge_perp];exact neg_neg_of_pos hj)
  rw [←act_wedge,full,wedge_scale₁,alter] at hh
  have he:=area v (Q u (perp v)) (M u v)
  change C u v*E u v-H u v*B u v=_ at he
  rw [hd,zero_mul,sub_zero] at he
  rw [he];exact mul_pos hj (pos_of_mul_pos_right hh (by norm_num))
set_option maxHeartbeats 500000 in
lemma coeff:(A u v+C u v)*(B u v+2*H u v)-(D u v+H u v)*(2*A u v+E u v)=(Affine.sq v)^3*Data.score u:=by
  simp [A,B,C,D,E,H,Q,M,X,Y,SaddleForm.matrix,act,perp,wedge,hom,model,Affine.sq,Data.score];ring
lemma hor_D {z:ℝ→Plane} (h:HasDerivAt z (s • q) t):HasDerivAt (xx v ∘ z) (s*xx v q) t:=by
  have hv:=((wedge_d h (hasDerivAt_const t (perp v))).div_const ((Affine.sq v)^2))
  apply hv.congr_deriv
  simp [xx,X,wedge];ring
lemma ver_D {z:ℝ→Plane} (h:HasDerivAt z (s • q) t):HasDerivAt (yy v ∘ z) (s*yy v q) t:=by
  apply ((line_d v h).div_const ((Affine.sq v)^2)).congr_deriv
  simp [yy,Y,wedge];ring
lemma cxx:Continuous (xx v):=by unfold xx X wedge;fun_prop
lemma cyy:Continuous (yy v):=by unfold yy Y wedge;fun_prop
lemma not_both (hn:v≠0) (hx:xx v p=0) (hy:yy v p=0):p=0:=by rw [coords (p:=p) hn,hx,hy];simp
lemma rayX (hn:v≠0) (hg:Guard f K) (hs:s≠0):∃p∈K,0<s*xx v p ∧ yy v p=0:=by
  obtain ⟨t,ht,he⟩:=hg.point (smul_ne_zero hs hn)
  rw [smul_smul] at he
  have hr:=sq_pos hn
  refine ⟨_,he.1,?_,?_⟩
  · rw [xx,X,wedge_scale₁,wedge_perp,←mul_div_assoc,show s*(t*s*Affine.sq v)=t*(s^2)*Affine.sq v by ring]
    positivity
  rw [yy,Y,wedge_scale₂,wedge_fixed,mul_zero,zero_div]
end Rotor
end Chambers.Portico
