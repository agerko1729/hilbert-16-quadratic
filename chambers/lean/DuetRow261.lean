import DuetAlign261

/-! Coordinates on an invariant secant. The second nullcline
is x = -m-ky. The coordinate B is the linear coefficient of
the first velocity restricted to this line. -/
open Set
noncomputable section
namespace Chambers.Duet
open Chambers.Affine
structure Row where
  u : ℝ
  e : ℝ
  m : ℝ
  k : ℝ
  h : ℝ
  r : ℝ
  B : ℝ

namespace Row
variable (w : Row)
def V := w.e+w.u
def A := w.u*(1-w.m^2)
def C := w.r-w.h*w.k-w.u*w.k^2
def H := (w.e*w.k-w.h)^2+4*w.V*w.r
def D := w.B^2-4*w.A*w.C
def shiftY := w.B+(2*w.u*w.k+w.h)*w.m

def form : Coeff := ![w.u,0,w.shiftY,-w.u,w.h,w.r,0,0,w.e*w.m,0,w.e,w.e*w.k]
def whereAt (y : ℝ) : Plane := (-w.m-w.k*y,y)
def poly (y : ℝ) := w.C*y^2+w.B*y+w.A

theorem velocity (x y : ℝ) : vel w.form (x,y) =
    (w.u*(1-x^2)+y*(w.shiftY+w.h*x+w.r*y),w.e*y*(x+w.m+w.k*y)) := by
  ext <;> simp [vel,hom,form] <;> ring

theorem nullcline (y : ℝ) : vel w.form (w.whereAt y) = (w.poly y,0) := by
  unfold whereAt
  rw [velocity]
  ext <;> simp only [poly,A,C,shiftY] <;> ring

theorem horizontal (x : ℝ) :
    det w.form (x,0) = (-2*w.u*x)*w.e*(x+w.m) ∧ tr w.form (x,0) = -2*w.u*x+w.e*(x+w.m) := by
  constructor <;> simp [det,tr,form] <;> ring

theorem derivative (y : ℝ) : det w.form (w.whereAt y) = -w.e*y*(2*w.C*y+w.B) := by
  simp [det,form,whereAt,shiftY,C]; ring

theorem angular : delta w.form = w.V^2*w.H := by
  simp [delta,form,Binary.delta,V,H]; ring

theorem leading (hu : w.u ≠ 0) (he : w.e ≠ 0) (hc : w.C ≠ 0) : LeadingRegular w.form := by
  rintro ⟨x,y⟩ hn hh
  have hy : w.e*y*(x+w.k*y) = 0 := by
    have h := congrArg Prod.snd hh
    simp [hom,form] at h
    linear_combination h
  have hx : -w.u*x^2+w.h*x*y+w.r*y^2 = 0 := by
    have h := congrArg Prod.fst hh
    simp [hom,form] at h
    linear_combination h
  by_cases hy' : y = 0
  · subst y
    simp [hu] at hx
    exact hn (by simp [hx])
  have he' := (mul_eq_zero.mp hy).resolve_left (mul_ne_zero he hy')
  rw [show x = -w.k*y by linarith only [he']] at hx
  apply mul_ne_zero hc (pow_ne_zero 2 hy')
  unfold C
  linear_combination hx

structure Shape : Prop where
  pos : 0 < w.u
  neg : w.e < 0
  low : -1 < w.m
  high : w.m < 1
  angle : w.H < 0

variable {w}

theorem Shape.constPos (h : Shape w) : 0 < w.A :=
  mul_pos h.pos (by nlinarith only [mul_pos (sub_pos.mpr h.high) (sub_pos.mpr h.low)])

theorem Shape.sign (h : Shape w) : w.V*w.C < 0 := by
  have he : 4*(w.V*w.C) = w.H-(2*w.V*w.k-(w.e*w.k-w.h))^2 := by
    unfold H V C; ring
  linarith only [he,h.angle,sq_nonneg (2*w.V*w.k-(w.e*w.k-w.h))]

theorem Shape.infinity (h : Shape w) : ¬badInfinity w.form ∧ angularTag w.form = 1 := by
  have hl := w.leading h.pos.ne' h.neg.ne (right_ne_zero_of_mul h.sign.ne)
  have hd : delta w.form < 0 := by
    rw [angular]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (left_ne_zero_of_mul h.sign.ne)) h.angle
  exact ⟨infinity_regular hl hd.ne,ite_eq_right hd.not_gt⟩

theorem Shape.ends (h : Shape w) : L ∈ Zeros.sources w.form ∧ R ∈ Zeros.sinks w.form := by
  have ha : 0 < w.e*(-1+w.m) := mul_pos_of_neg_of_neg h.neg (by linarith only [h.high])
  have hb : w.e*(1+w.m) < 0 := mul_neg_of_neg_of_pos h.neg (by linarith only [h.low])
  have hp := h.pos
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · change vel w.form L = 0; simp [L,velocity]
  · rw [L,(horizontal _ _).1]; nlinarith only [mul_pos hp ha]
  · rw [L,(horizontal _ _).2]; linarith only [hp,ha]
  · change vel w.form R = 0; simp [R,velocity]
  · rw [R,(horizontal _ _).1]; nlinarith only [mul_neg_of_pos_of_neg hp hb]
  · rw [R,(horizontal _ _).2]; linarith only [hp,hb]

theorem Shape.other (h : Shape w) {p : Plane} (hp : vel w.form p = 0) (hn : p ≠ L) (hm : p ≠ R) :
    ∃ y, p = w.whereAt y ∧ w.poly y = 0 := by
  obtain ⟨x,y⟩ := p
  have hh := hp
  rw [velocity] at hh
  have ha := congrArg Prod.snd hh
  have hb := congrArg Prod.fst hh
  by_cases hz : y = 0
  · subst y
    simp [h.pos.ne'] at hb
    have hh' : (x+1)*(x-1) = 0 := by nlinarith only [hb]
    rcases mul_eq_zero.mp hh' with hh'|hh'
    · exact (hn (Prod.ext (by change x = -1; linarith only [hh']) rfl)).elim
    exact (hm (Prod.ext (sub_eq_zero.mp hh') rfl)).elim
  have hr := (mul_eq_zero.mp ha).resolve_left (mul_ne_zero h.neg.ne hz)
  have he : (x,y) = w.whereAt y := Prod.ext (by change x = -w.m-w.k*y; linarith only [hr]) rfl
  rw [he,nullcline] at hp
  exact ⟨y,he,congrArg Prod.fst hp⟩

end Row
end Chambers.Duet
