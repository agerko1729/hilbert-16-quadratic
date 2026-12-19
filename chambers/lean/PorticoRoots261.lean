import PorticoColour261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Data
variable {u z w:Data} {s r:ℝ}
variable {l m n:ℝ}
def P (u:Data) (x:ℝ):=a u*x^2+b u*x+c u
def R (u:Data) (x:ℝ):=d u*x^2-2*a u*x+(1-b u)/2
def H (u:Data) (x:ℝ):=x*P u x+R u x
def test (u:Data) (p:Plane):= (4*(a u)^2+2*b u*d u)*p.1^2+2*(2*c u*d u-a u*(1-b u))*p.1*p.2+
    (b u*(b u-1)-4*a u*c u)*p.2^2
lemma test_value:test u p= -determinant (SaddleForm.matrix (model u) p 0):=by
  simp [test,SaddleForm.matrix,model,determinant,wedge];ring
lemma testing:Open u ↔ ∀p:Plane,p≠0→0<test u p:=by
  simp only [Open,SaddleForm.neg_iff,test_value,neg_pos]
lemma Open.discriminant (h:Open u):0<(b u)^2-4*a u*c u:=by
  have hy:=testing.mp h (0,1) (by simp)
  have hh:0<(b u)^2-4*a u*c u-b u:=by unfold test at hy;linarith only [hy]
  have hn:(-2*c u,b u)≠(0:Plane):=by
    intro he
    have h₁:c u=0:=by have hv:=congrArg Prod.fst he;simp at hv;exact hv
    have h₂:b u=0:=congrArg Prod.snd he
    rw [h₁,h₂] at hh;norm_num at hh
  have ht:=testing.mp h _ hn
  have hi:test u (-2*c u,b u)=((b u)^2-4*a u*c u)*((b u)^2-4*a u*c u-b u):=by unfold test;ring
  rw [hi] at ht
  exact pos_of_mul_pos_left ht hh.le
def polynomial (A l r D:ℝ):Data:=((A,-A*(l+r)),(A*l*r,D))
def Split (u:Data) (l r:ℝ):=l<r ∧ u=polynomial (a u) l r (d u)
lemma Split.b_eq (h:Split u l r):b u= -a u*(l+r):=congrArg b h.2
lemma Split.c_eq (h:Split u l r):c u=a u*l*r:=congrArg c h.2
lemma Split.factor (h:Split u l r) (x:ℝ):P u x=a u*(x-l)*(x-r):=by
  unfold P;rw [h.b_eq,h.c_eq];ring
lemma Split.criterion (h:Split u l r):Open u ↔ 0<a u*R u l ∧ a u*R u r<0:=by
  have he (p:Plane): (r-l)*test u p=2*(a u*R u l*(p.1-r*p.2)^2-a u*R u r*(p.1-l*p.2)^2):=by
    unfold test R;rw [h.b_eq,h.c_eq];ring
  have hv:=sub_pos.mpr h.1
  rw [testing];constructor
  · intro hz
    have hl:=mul_pos hv (hz (l,1) (by simp))
    have hr:=mul_pos hv (hz (r,1) (by simp))
    rw [he] at hl hr
    simp only [mul_one,sub_self,zero_pow (by decide:2≠0),mul_zero,sub_zero,zero_sub] at hl hr
    exact ⟨pos_of_mul_pos_left (pos_of_mul_pos_right hl (by norm_num)) (sq_nonneg _),
      neg_of_mul_neg_left (neg_pos.mp (pos_of_mul_pos_right hr (by norm_num))) (sq_nonneg _)⟩
  rintro ⟨hl,hr⟩ p hp
  apply pos_of_mul_pos_right _ hv.le
  rw [he];apply mul_pos (by norm_num);apply sub_pos.mpr
  by_cases hi:p.1-r*p.2=0
  · have hj:p.1-l*p.2≠0:=by
      intro hj
      have ht:(r-l)*p.2=0:=by linarith only [hi,hj]
      have hy: p.2=0:=(mul_eq_zero.mp ht).resolve_left hv.ne'
      exact hp (Prod.ext (by simpa [hy] using hi) hy)
    rw [hi,zero_pow (by decide:2≠0),mul_zero]
    exact mul_neg_of_neg_of_pos hr (sq_pos_of_ne_zero hj)
  exact (mul_nonpos_of_nonpos_of_nonneg hr.le (sq_nonneg _)).trans_lt (mul_pos hl (sq_pos_of_ne_zero hi))
lemma Open.split (h:Open u) (hn:a u≠0):∃l r,Split u l r:=by
  let A:=b u/(2*a u)
  let X:=((b u)^2-4*a u*c u)/(2*a u)^2
  let B:=Real.sqrt X
  have hi:0<X:=div_pos h.discriminant (sq_pos_of_ne_zero (mul_ne_zero (by norm_num) hn))
  have hj:0<B:=Real.sqrt_pos.2 hi
  have hb:b u=2*a u*A:=by unfold A;field_simp
  have hc:c u=a u*(A^2-B^2):=by
    rw [show B^2=X from Real.sq_sqrt hi.le];unfold X A;field_simp;ring
  refine ⟨-A-B,-A+B,by linarith only [hj],Prod.ext (Prod.ext rfl ?_) (Prod.ext ?_ rfl)⟩
  · change b u= -a u*(_+_);rw [hb];ring
  change c u=a u*_*_;rw [hc];ring
end Data
end Chambers.Portico
