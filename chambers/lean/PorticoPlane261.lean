import PorticoDry261
import HingePersist261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Rotor
open Data (model)
variable {u:Data}
def X (v p:Plane):=wedge p (perp v)
def Y (v p:Plane):=wedge v p
def xx (v p:Plane):=X v p/(Affine.sq v)^2
def yy (v p:Plane):=Y v p/(Affine.sq v)^2
def Q (u:Data) (p:Plane):=hom (model u) p 0
def M (u:Data) (v:Plane):=act (SaddleForm.matrix (model u) v 0) (perp v)
def A (u:Data) (v:Plane):=X v (Q u v)
def B (u:Data) (v:Plane):=X v (M u v)
def C (u:Data) (v:Plane):=X v (Q u (perp v))
def D (u:Data) (v:Plane):=Y v (Q u v)
def E (u:Data) (v:Plane):=Y v (M u v)
def H (u:Data) (v:Plane):=Y v (Q u (perp v))
lemma coords (hn:v≠0):p=Affine.sq v • (xx v p • v+yy v p • perp v):=by
  let r:=Affine.sq v
  have hr:= (sq_pos hn).ne'
  ext <;> simp [xx,yy,X,Y,wedge,perp] <;> field_simp <;> unfold Affine.sq <;> ring
lemma square (f:Coeff) (p q:Plane) (x y:ℝ):hom f (x • p+y • q) 0 =
    x^2 • hom f p 0+(x*y) • act (SaddleForm.matrix f p 0) q+y^2 • hom f q 0:=by
  ext <;> simp [hom,act,SaddleForm.matrix] <;> ring
lemma model_vel:vel (model u) p=perp p+Q u p:=by ext <;> simp [vel,hom,perp,Q,model] <;> ring
lemma force (hn:v≠0):Q u p=(Affine.sq v)^2 • ((xx v p)^2 • Q u v+(xx v p*yy v p) • M u v+(yy v p)^2 • Q u (perp v)):=by
  unfold Q M;nth_rewrite 1 [coords (p:=p) hn]
  rw [smul_add,smul_smul,smul_smul,square,smul_add,smul_add,smul_smul,smul_smul,smul_smul,mul_pow,mul_pow]
  rw [show Affine.sq v*xx v p*(Affine.sq v*yy v p)=(Affine.sq v)^2*(xx v p*yy v p) by ring]
lemma horizontal (hn:v≠0):xx v (vel (model u) p)= -yy v p+A u v*(xx v p)^2+B u v*xx v p*yy v p+C u v*(yy v p)^2:=by
  rw [model_vel,force hn]
  unfold A B C;generalize xx v p=x;generalize hy:yy v p=y
  have hv:Affine.sq v≠0:=(sq_pos hn).ne'
  simp only [xx,yy,X,Y,wedge,perp,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hy ⊢
  field_simp at hy ⊢
  linear_combination -hy
lemma vertical (hn:v≠0):yy v (vel (model u) p)= xx v p+D u v*(xx v p)^2+E u v*xx v p*yy v p+H u v*(yy v p)^2:=by
  rw [model_vel,force hn]
  unfold D E H;generalize hx:xx v p=x;generalize yy v p=y
  have hv:Affine.sq v≠0:=(sq_pos hn).ne'
  simp only [xx,yy,X,Y,wedge,perp,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hx ⊢
  field_simp at hx ⊢
  linear_combination hx
lemma spin (hn:v≠0) (hd:D u v=0):Hinge.spin (model u) p v=Affine.sq v*(1+E u v*yy v p):=by
  nth_rewrite 1 [coords (p:=p) hn]
  generalize xx v p=x;generalize yy v p=y
  simp [D,Hinge.spin,E,Y,Q,M,act,SaddleForm.matrix,model,wedge,perp,hom,jac,Affine.sq] at hd ⊢
  linear_combination 2*x*(v.1^2+v.2^2)*hd
end Rotor
end Chambers.Portico
