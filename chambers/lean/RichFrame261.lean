import RichField261
import SingleVacant261
open Set
noncomputable section
namespace Chambers.Sct.Rich
open Chambers.Affine Twin
variable {P:Base} {s v k a b d V:ℝ} {M:Matrix2} {u:Plane}
theorem metric_push (hv:0<v) (hk:0<k) (ha:1<a) (hs:0<s)
    (f:Pushes M u (Branch.F v k a b d V) (s • P.W)) (hm:act M (1,0)+u=0) :
    M.2=(-k*M.1.2,k*M.1.1) := by
  have e: s=2*v*k := by
    have hx:det P.W 0=1:=(SecWeak.origin ..).2.2
    have ht:=(f.eigenvalues (1,0)).2
    rw [hm,smul_det,hx,mul_one,Branch.area (zero_lt_one.trans ha).ne'] at ht
    nlinarith only [ht,hs,mul_pos hv hk]
  have hc:=f.derivative (1,0)
  rw [hm] at hc
  have hp:=congrArg (fun N:Matrix2=>N.1.1) hc
  have hq:=congrArg (fun N:Matrix2=>N.1.2) hc
  simp [jac,Base.W,SecWeak.S,Branch.F,Branch.P,Pair.form,compose,act,e] at hp hq
  apply Prod.ext
  · apply mul_left_cancel₀ (show 2*v≠0 by positivity);dsimp;linarith only [hp]
  apply mul_left_cancel₀ (show 2*v≠0 by positivity);dsimp;linarith only [hq]
theorem jet_push (hv:0<v) (hk:0<k) (ha:1<a) (hs:0<s)
    (f:Pushes M u (Branch.F v k a b d V) (s • P.W)) (hm:act M (1,0)+u=0) :
    Hopf.first (Branch.F v k a b d V) (1,0)=s^2*Affine.sq M.1*P.first := by
  have he:=metric_push hv hk ha hs f hm
  let x:=M.1.1
  let y:=M.1.2
  have zx:act M (1,0)=(x,y) := by simp [act,x,y]
  have zy:act M (0,1/k)=(-y,x) := by
    simp [act,x,y,he];constructor <;>field_simp
  have hp:=f.boundary (1,0)
  have hq:=f.boundary (0,1/k)
  rw [zx,smul_hom] at hp
  rw [zy,smul_hom] at hq
  have hn: a≠0 := (zero_lt_one.trans ha).ne'
  have hm₁:hom (Branch.F v k a b d V) (1,0) 0=(0,v) := by simp [Branch.F,Branch.P,Pair.form,hom]
  have hm₂:hom (Branch.F v k a b d V) (0,1/k) 0=(v*k*b,v*V) := by
    simp [Branch.F,Branch.P,Pair.form,hom];constructor <;>field_simp
  rw [hm₁] at hp
  rw [hm₂] at hq
  have hf: s*(x^2+y^2)*(P.h-P.d)=v*k*(x*b-y*(1+V)) := by
    have h₁:=congrArg Prod.fst hp
    have h₂:=congrArg Prod.fst hq
    simp [Base.W,SecWeak.S,hom,act,he,x,y] at h₁ h₂ ⊢
    linear_combination h₁+h₂
  have hg: s*(x^2+y^2)*(-1-P.b)=v*k*(y*b+x*(1+V)) := by
    have h₁:=congrArg Prod.snd hp
    have h₂:=congrArg Prod.snd hq
    simp [Base.W,SecWeak.S,hom,act,he,x,y] at h₁ h₂ ⊢
    linear_combination h₁+h₂
  have ht (q:Plane) : s*tr P.W (act M q)=tr (Branch.F v k a b d V) ((1,0)+q) := by
    rw [←smul_tr,←(f.eigenvalues _).1,act_add,add_right_comm,hm,zero_add]
  have hr : s*(P.d*x-Glide.K P*y)= -v*k*d := by
    have hx:=ht (1,0)
    rw [zx,trace] at hx
    simp [tr,Branch.F,Branch.P,Pair.form] at hx
    linarith only [hx]
  have hl : s*(-P.d*y-Glide.K P*x)=v*k*(2*V-a) := by
    have hx:=ht (0,1/k)
    rw [zy,trace] at hx
    simp [tr,Branch.F,Branch.P,Pair.form] at hx
    field_simp at hx
    linarith only [hx]
  rw [Branch.first hv hk hn,Glide.ell]
  unfold Glide.c Branch.L
  change (v*k)^2*(d*(1+V)+(2*V-a)*b)=s^2*(x^2+y^2)*((1+P.b)*P.d-Glide.K P*(P.h-P.d))
  linear_combination s*Glide.K P*hf+s*P.d*hg+v*k*(1+V)*hr-v*k*b*hl
theorem sign_push {q:Pair} (h:q.Good) (hs:0<s)
    (f:Pushes M u (q.form (-q.β)) (s • P.W)) (hm:act M (1,0)+u=0) :
    q.quantity<0 ↔ P.first<0 := by
  have hp:0<Affine.sq M.1 := sq_pos (fun e=>f.nonsingular (by simp [determinant,wedge,e]))
  obtain ⟨v,k,A,b,d,V,hv,hk,ha,rfl⟩:=Branch.scale_parameters h
  unfold Pair.quantity
  have hb: -(Branch.P v k A b d V).β=v*k*d := by simp [Branch.P]
  rw [hb] at f ⊢
  change Hopf.first (Branch.F v k A b d V) (1,0)<0 ↔ _
  rw [jet_push hv hk ha hs f hm]
  exact ⟨fun hz=>neg_of_mul_neg_right hz (mul_pos (sq_pos_of_pos hs) hp).le,
        mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_pos hs) hp)⟩
end Chambers.Sct.Rich