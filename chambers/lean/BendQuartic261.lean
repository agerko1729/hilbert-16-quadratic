import BendFrame261

/-! Factoring the nullcline quartic by the two specified roots
    leaves a quadratic. Its strict negative value at the test
    abscissa certifies two distinct roots on the opposite side. -/
open Set
noncomputable section
namespace Chambers.Flank
open Chambers.Affine
open Offset (Raw)
def groove (p : Raw) (x : ℝ) := p.q*x^4-p.g*p.d*x^3+(p.j-p.g*p.B)*x^2+p.e*x+p.C
def post (p : Raw) (x : ℝ) : Plane := (-p.g*x,x⁻¹)

theorem groove_at (p : Raw) (h : |p.g|=1) {x : ℝ} (hx : x≠0) :
    groove p x=x^2*(vel p.make (post p x)).1 := by
  rcases (unit_iff _).mp h with he|he <;>simp [groove,post,vel,hom,Raw.make,he] <;>field_simp <;>ring

theorem Well.Base.groove {v : Well} (h : v.Base) (t x : ℝ) :
    groove (v.raw t) x= -v.p*(x-1)*(x-v.a)*(x+v.b)*(x+v.c) := by
  rw [v.terms h.unit]
  rcases (unit_iff _).mp h.unit with he|he <;>
    simp [Flank.groove,Well.data,Well.T,Binest.Data.E,Binest.Data.J,he] <;>ring

structure Channel (p : Raw) (a z : ℝ) : Prop where
  unit : |p.g|=1
  neg : p.q<0
  angular : p.B^2+4*(1-p.q)*p.C<0
  polar : 0<(1+2*p.q)*p.g
  pos : 1<a
  test : 0<z
  mark : groove p 1=0
  saddle : groove p a=0
  split : 0<groove p (-z)

namespace Channel
variable (p : Raw) (a : ℝ)
def S := 1+a-p.g*p.d/p.q
def P := p.C/(p.q*a)
def Q := Real.sqrt ((S p a)^2-4*P p a)
def pack : Well := ⟨-p.q,a,(S p a-Q p a)/2,(S p a+Q p a)/2,p.g⟩

variable {p a} {z : ℝ} (h : Channel p a z)
include h
theorem sum : p.q*(S p a-1-a)= -p.g*p.d := by unfold S;field_simp [h.neg.ne]; ring
theorem product : p.q*a*P p a=p.C := by
  unfold P
  exact mul_div_cancel₀ _ (mul_ne_zero h.neg.ne (zero_lt_one.trans h.pos).ne')
theorem positive : 0<P p a := by
  have hu : p.C<0 := by
    by_contra! hr
    nlinarith only [h.angular,sq_nonneg p.B,mul_nonneg (sub_nonneg.mpr (h.neg.trans zero_lt_one).le) hr]
  exact div_pos_of_neg_of_neg hu (mul_neg_of_neg_of_pos h.neg (zero_lt_one.trans h.pos))
theorem coeff :
    p.j-p.g*p.B=p.q*(a+P p a-(1+a)*S p a) ∧ p.e=p.q*(a*S p a-(1+a)*P p a) := by
  let j := p.j-p.g*p.B-p.q*(a+P p a-(1+a)*S p a)
  let e := p.e-p.q*(a*S p a-(1+a)*P p a)
  have hh (x : ℝ) : groove p x=p.q*(x-1)*(x-a)*(x^2+S p a*x+P p a)+x*(x*j+e) := by
    unfold groove j e
    linear_combination -x^3*h.sum-h.product
  have ha : j+e=0 := by simpa [h.mark] using (hh 1).symm
  have hb : a*j+e=0 := by
    have hv := hh a
    simp only [h.saddle,sub_self,mul_zero,zero_mul,zero_add] at hv
    exact (mul_eq_zero.mp hv.symm).resolve_left (zero_lt_one.trans h.pos).ne'
  have hc : j=0 := (mul_eq_zero.mp (show (a-1)*j=0 by linarith only [ha,hb])).resolve_left
    (sub_pos.mpr h.pos).ne'
  exact ⟨sub_eq_zero.mp hc,sub_eq_zero.mp (show e=0 by linarith only [hc,ha])⟩

theorem factor (x : ℝ) : groove p x=p.q*(x-1)*(x-a)*(x^2+S p a*x+P p a) := by
  unfold groove
  linear_combination -x^3*h.sum-h.product+x^2*h.coeff.1+x*h.coeff.2

theorem open_gap : z^2-S p a*z+P p a<0 := by
  have he := h.split
  rw [h.factor] at he
  have hp : p.q*(-z-1)*(-z-a)<0 := mul_neg_of_pos_of_neg
    (mul_pos_of_neg_of_neg h.neg (by linarith only [h.test])) (by linarith only [h.test,h.pos])
  nlinarith only [neg_of_mul_pos_right he hp.le]

theorem disc : 0<(S p a)^2-4*P p a := by nlinarith only [sq_nonneg (2*z-S p a),h.open_gap]
theorem diff : (Q p a)^2=(S p a)^2-4*P p a := Real.sq_sqrt h.disc.le
theorem base : (pack p a).Base := by
  have hu : 0<Q p a := Real.sqrt_pos.mpr h.disc
  have hs : 0<S p a := pos_of_mul_pos_left (show 0<S p a*z by
    nlinarith only [h.open_gap,sq_nonneg z,h.positive]) h.test.le
  refine ⟨neg_pos.mpr h.neg,h.unit,?_,h.pos,?_,?_⟩
  · simpa [pack,Well.A] using h.polar
  · change 0<(S p a-Q p a)/2
    nlinarith only [hs,hu,h.diff,h.positive]
  change (S p a-Q p a)/2<(S p a+Q p a)/2
  linarith only [hu]

end Channel
end Chambers.Flank