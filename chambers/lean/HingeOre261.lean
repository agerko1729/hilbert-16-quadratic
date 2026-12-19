import HingePort261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
variable {d t s k l h:ℝ}
variable {R ε:ℝ} {P:ℝ→Coeff} {a b:Coeff}
open Skies.Median.Haven (Bare)
namespace Ore
variable {A B D W N:ℝ}

def F (A B D W:ℝ):Coeff:=![0,0,-1,0,A,-B,0,1,0,1,-D,W-1]
def C (A B D W:ℝ):=(1-W)*A^2+D*B*A-B^2
def E (A B D W:ℝ):=(1+A)*W^2-D*B*W-B^2
def T (A W:ℝ):=2-A-2*W
def first (A B D W:ℝ):=D*W+T A W*B
def slot (A D x:ℝ):=x^2-D*x-(1+A)
def wing (A B D W x:ℝ):=x*slot A D x+W*x+B
structure Open (A B D W:ℝ):Prop where
  pos:0<A
  cut:0<C A B D W
  warm:0<D
  wide:0<W
  edge:0<E A B D W
theorem flat (A B D W:ℝ):tr (F A B D W) 0=0:=by simp [F,tr,jac]
theorem positive (A B D W:ℝ):det (F A B D W) 0=1:=by simp [F,det,jac,determinant,wedge]
theorem axis (A B D W:ℝ):Axis (F A B D W):=by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · simp [field_eval,F,vel,hom]
  · rw [field_trace,field_det,flat,positive];norm_num
  · simp [vel,pole,F,hom]
  · simp [jac,F]
theorem heat (A B D W:ℝ):tr (F A B D W) pole=D:=by simp [F,tr,pole,jac]
theorem loss (A B D W:ℝ):det (F A B D W) pole= -(1+A):=by simp [F,det,jac,pole,determinant,wedge];ring
theorem halfJac (A B D W x y:ℝ):A * Binary.halfJac 0 A (-B) 1 (-D) (W-1) x y=
    -(A*x-B*y)^2-C A B D W*y^2:=by simp [F,Binary.halfJac,C];ring
theorem low:leadingTag (F A B D W)= -2 ↔ 0<A ∧ 0<C A B D W:=by
  change Binary.leadingClass 0 A (-B) 1 (-D) (W-1)= -2 ↔ _
  rw [Binary.negdef_iff]
  constructor
  · intro h
    have ha:0<A:=by simpa [F,Binary.halfJac] using h 1 0 (Or.inl one_ne_zero)
    have hc:=mul_neg_of_pos_of_neg ha (h B A (Or.inr ha.ne'))
    rw [halfJac,mul_comm A B,sub_self,zero_pow (by decide),neg_zero,zero_sub,neg_neg_iff_pos] at hc
    exact ⟨ha,pos_of_mul_pos_left hc (sq_nonneg A)⟩
  rintro ⟨ha,hc⟩ x y hv
  apply neg_of_mul_neg_right _ ha.le
  rw [halfJac]
  by_cases he:y=0
  · rw [he,mul_zero,sub_zero,zero_pow (by decide),mul_zero,sub_zero]
    exact neg_neg_of_pos (sq_pos_of_ne_zero (mul_ne_zero ha.ne' (hv.resolve_right (not_not.mpr he))))
  exact sub_neg.mpr ((neg_nonpos.mpr (sq_nonneg _)).trans_lt (mul_pos hc (sq_pos_of_ne_zero he)))
theorem angular (A B D W x y:ℝ):ang (F A B D W) (x*y,y)=y^3 * wing A B D W x:=by
  simp [ang,F,hom,wing,slot];ring
theorem slope (A B D W x y:ℝ):spin (F A B D W) pole (x*y,y)= -y^2 * slot A D x:=by
  simp [spin,F,pole,act,jac,wedge,slot];ring
theorem aligned:Aligned (F A B D W) pole ↔ ∀x,wing A B D W x=0→slot A D x<0:=by
  constructor
  · intro h x hx
    have ha:=h (x*1,1) (by simp) (by rw [angular,hx,mul_zero])
    rw [slope] at ha
    simpa using ha
  rintro h ⟨x,y⟩ hn hx
  have hy:y≠0:=by
    intro he
    subst y
    have ht:x≠0:=by simpa using hn
    simp [ang,F,hom,ht] at hx
  rw [←div_mul_cancel₀ x hy,angular] at hx
  rw [←div_mul_cancel₀ x hy,slope]
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos (sq_pos_of_ne_zero hy))
    (h _ ((mul_eq_zero.mp hx).resolve_left (pow_ne_zero _ hy)))

end Ore

end Chambers.Hinge
