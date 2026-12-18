import SecRepresent261

/-! A generator normalized by its lower-left entry.
Positive scalar multiples define the same outward angles. -/
open Set
noncomputable section
namespace Chambers.SecPair.Gauge
open Node Node.Elliptic Chambers.Affine
variable {f g : Coeff} {x u s t : ℝ} {A : Matrix2}

def L (x u t : ℝ) : Matrix2 := ((1-t*x/2,-t),(t*u,1+t*x/2))
def H (x u : ℝ) := u-x^2/4
def pace (x u : ℝ) (A : Matrix2) := u*A.1.2-A.2.1+x/2*(A.2.2-A.1.1)

theorem unit (x u : ℝ) : L x u 0=Id2 := by simp [L,Id2]
theorem value (x u t : ℝ) : determinant (L x u t)=1+t^2*H x u := by unfold L H determinant wedge;ring
theorem mark (x u t : ℝ) (A : Matrix2) :
    trace (compose (L x u t) A)=trace A+t*pace x u A := by unfold L pace trace compose act;ring
theorem positive (h : x^2<4*u) (t : ℝ) : 0<determinant (L x u t) := by
  have he : 0<H x u := by unfold H;linarith only [h]
  rw [value];positivity
theorem domain (h : x^2<4*u) : 0<u := by linarith only [h,sq_nonneg x]
theorem definite (h : x^2<4*u) : (-x/u)^2<4*(1/u) := by
  have hu := domain h
  field_simp
  linarith only [h]
theorem equiv (h : x^2<4*u) (t : ℝ) : L x u t=M (1/u) (-x/u) (-t*u) := by
  have hu := (domain h).ne'
  ext <;> simp [L,M] <;> field_simp

theorem wedge_eq (x u t : ℝ) (p : Plane) :
    wedge (act (L x u t) p) p=t*(p.1^2-x*p.1*p.2+u*p.2^2) := by unfold wedge act L;ring

theorem fit (hu : 0<u) (h : fits f (L x u 1)) : Factored f (1/u) (-x/u) := by
  obtain ⟨b,c,h⟩ := h
  refine ⟨b*u,c*u,fun p => ?_⟩
  rw [h,wedge_eq,Q];field_simp;ring

theorem unfit (hu : 0<u) (h : Factored f (1/u) (-x/u)) : fits f (L x u 1) := by
  obtain ⟨b,c,h⟩ := h
  refine ⟨b/u,c/u,fun p => ?_⟩
  rw [h,wedge_eq,Q];field_simp;ring

theorem speed (hd : x^2<4*u) (hf : (trace A)^2≤4*determinant A) (hA : 0<A.1.2) : 0<pace x u A := by
  apply pos_of_mul_pos_right _ hA.le
  have hs := mul_lt_mul_of_pos_right hd (sq_pos_of_pos hA)
  unfold trace determinant wedge at hf
  unfold pace
  nlinarith only [hf,hs,sq_nonneg (A.1.1-A.2.2-x*A.1.2)]

theorem clear (x u t : ℝ) (p : Plane) :
    act (L x u t) (act (L x u (-t)) p)=determinant (L x u (-t)) • p := by
  ext <;> simp [L,act,determinant,wedge] <;> ring

theorem boost (x u t : ℝ) (A : Matrix2) :
    pace x u (compose (L x u t) A)=pace x u A-t*H x u*trace A := by
  unfold L pace compose act H trace;ring

theorem positive_entry (hd : x^2<4*u) (hf : Focus A) (hs : 0<pace x u A) : 0<A.1.2 := by
  have hu := domain hd
  have he : rate (1/u) (-x/u) A= -pace x u A/u := by unfold rate pace;field_simp;ring
  have ht := rate_sign (definite hd) hf
  rw [he,neg_div,neg_neg] at ht
  exact pos_of_mul_pos_left ht (div_pos hs hu).le

theorem B_eq (P : Base) (ht : t<1) : P.B t=(1-t) • L P.x P.u (t/(1-t)) := by
  have he := (sub_pos.mpr ht).ne'
  ext <;> simp [Base.B,L] <;> field_simp

theorem time_eq (P : Base) (_ht : t<1) (hp : 0<P.u) :
    tr (P.F t) 0/pace P.x P.u (jac (P.F t) 0)=t/(1-t) := by
  have he : pace P.x P.u (jac (P.F t) 0)=(1-t)*(P.u+1) := by
    rw [Base.F,jac_left]
    simp [pace,compose,act,Base.W,Base.B,SecWeak.S,jac];ring
  rw [he,P.mark,mul_div_mul_right _ _ (by linarith : P.u+1≠0)]

end Chambers.SecPair.Gauge
