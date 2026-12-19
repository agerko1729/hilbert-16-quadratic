import PorticoRoots261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Data
variable {u z w:Data} {s r:ℝ}
variable {l m n A:ℝ}
def radial (A x t y:ℝ):Data:= ((A,1+2*A*x*t*y),
  (A*(2+x*t+x*y+t*y),-A*(x+t+y)-(1+2*A*x*t*y)))
lemma radial_poly:H (radial A x t y) s=A*(s-x)*(s-t)*(s-y):=by
  unfold radial H P R a b c d;ring
def Three (u:Data) (x t y:ℝ):=x<t ∧ t<y ∧ u=radial (a u) x t y ∧
  0<a u*P u x ∧ a u*P u t<0 ∧ 0<a u*P u y
lemma Three.poly (h:Three u x t y) (s:ℝ):H u s=a u*(s-x)*(s-t)*(s-y):=by
  exact (congrArg (fun v=>H v s) h.2.2.1).trans radial_poly
lemma Three.roots (h:Three u x t y) (hh:H u s=0):s=x ∨ s=t ∨ s=y:=by
  rw [h.poly] at hh
  have ha:a u≠0:=left_ne_zero_of_mul h.2.2.2.1.ne'
  simpa only [mul_eq_zero,ha,false_or,sub_eq_zero,or_assoc] using hh
theorem Open.three (h:Open u) (ha:a u≠0):∃x t y,Three u x t y:=by
  obtain ⟨l,r,hp⟩:=h.split ha
  obtain ⟨hl,hr⟩:=hp.criterion.mp h
  have ha' :=sq_pos_of_ne_zero ha
  let F:=fun s=>a u*H u s
  have hf:Continuous F:=by unfold F H P R;fun_prop
  have hl':0<F l:=by simpa only [F,H,hp.factor,sub_self,mul_zero,zero_mul,zero_add] using hl
  have hr':F r<0:=by simpa only [F,H,hp.factor,sub_self,mul_zero,zero_mul,zero_add] using hr
  obtain ⟨t,⟨hlt,htr⟩,ht⟩:=intermediate_value_Ioo' hp.1.le hf.continuousOn ⟨hr',hl'⟩
  have he:H u t=0:=(mul_eq_zero.mp ht).resolve_left ha
  let B:=(b u+d u+a u*t)/(2*a u)
  let X:=B^2-(c u-2*a u+(b u+d u+a u*t)*t)/(a u)
  have hb:2*a u*B=b u+d u+a u*t:=by unfold B;field_simp
  have hc:a u*(B^2-X)=c u-2*a u+(b u+d u+a u*t)*t:=by unfold X;field_simp;ring
  have hh (s:ℝ):H u s= a u*(s-t)*((s+B)^2-X):=by
    unfold H P R at he ⊢
    linear_combination he-(s-t)*s*hb-(s-t)*hc
  have hi (s:ℝ): F s=(a u)^2*(s-t)*((s+B)^2-X):=by unfold F;rw [hh];ring
  rw [hi] at hl' hr'
  have h₁: (l+B)^2<X:=sub_neg.mp (neg_of_mul_pos_right hl' (mul_nonpos_of_nonneg_of_nonpos ha'.le (sub_nonpos.mpr hlt.le)))
  have h₂: (r+B)^2<X:=sub_neg.mp (neg_of_mul_neg_right hr' (mul_nonneg ha'.le (sub_nonneg.mpr htr.le)))
  let D:=Real.sqrt X
  have hj:0≤D:=Real.sqrt_nonneg _
  have hk:D^2=X:=Real.sq_sqrt ((sq_nonneg _).trans h₁.le)
  let x:= -B-D
  let y:= -B+D
  have hx:x<l:=by unfold x;nlinarith only [hj,hk,h₁]
  have hy:r<y:=by unfold y;nlinarith only [hj,hk,h₂]
  have hu:u=radial (a u) x t y:=by
    have ht (s:ℝ):H u s=H (radial (a u) x t y) s:=by rw [radial_poly,hh,←hk];unfold x y;ring
    let v:=radial (a u) x t y
    have ha':a u=a v:=rfl
    have he (s:ℝ):H u s=H v s:=ht s
    have h₁:=he 0
    have h₂:=he 1
    have h₃:=he (-1)
    unfold H P R at h₁ h₂ h₃
    have hb:b u=b v:=by linarith only [h₁]
    have hc:c u=c v:=by linarith only [ha',h₂,h₃]
    have hd:d u=d v:=by linarith only [hb,h₂,h₃]
    exact Prod.ext (Prod.ext ha' hb) (Prod.ext hc hd)
  have hg (s:ℝ):a u*P u s=(a u)^2*((s-l)*(s-r)):=by rw [hp.factor];ring
  refine ⟨x,t,y,hx.trans hlt,htr.trans hy,hu,?_,?_,?_⟩ <;>rw [hg]
  · exact mul_pos ha' (mul_pos_of_neg_of_neg (sub_neg.mpr hx) (sub_neg.mpr (hx.trans hp.1)))
  · exact mul_neg_of_pos_of_neg ha' (mul_neg_of_pos_of_neg (sub_pos.mpr hlt) (sub_neg.mpr htr))
  exact mul_pos ha' (mul_pos (sub_pos.mpr (hp.1.trans hy)) (sub_pos.mpr hy))
def knot (u:Data) (t:ℝ):Plane:=(t/P u t,1/P u t)
lemma stationary (h:H u t=0) (hn:P u t≠0):vel (model u) (knot u t)=0:=by
  ext <;>simp [vel,hom,model,knot] <;>field_simp
  · unfold P;ring
  unfold H R at h;linear_combination 2*h
lemma locate (h:vel (model u) p=0) (hn:p.2≠0):∃t,H u t=0 ∧ p=knot u t ∧ p.2*P u t=1:=by
  let t:=p.1/p.2
  have he:t*p.2=p.1:=div_mul_cancel₀ _ hn
  have h₁:=congrArg Prod.fst h
  have h₂:=congrArg Prod.snd h
  simp [vel,hom,model,←he] at h₁ h₂
  have hk: p.2*P u t=1:=by apply mul_left_cancel₀ hn;unfold P;linear_combination h₁
  have hi: P u t≠0:=right_ne_zero_of_mul (hk.trans_ne one_ne_zero)
  have hy:p.2=1/P u t:=(eq_div_iff hi).mpr hk
  refine ⟨t,?_,Prod.ext ?_ hy,hk⟩
  · apply mul_left_cancel₀ (pow_ne_zero 2 hn);unfold H R
    linear_combination p.2*t*hk+h₂
  change p.1=t/P u t;rw [←he,hy];ring
end Data
end Chambers.Portico
