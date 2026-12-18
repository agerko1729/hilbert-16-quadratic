import BinestLine261
import BinestSpace261

/-! Return a secant perturbation to rectangular coordinates.
The complementary pair can be recovered from its product
and difference, using the positive square root. -/
noncomputable section
namespace Chambers.Binest.Data
open Chambers.Affine

variable (w : Data) (c : ℝ)
def n := 1+c*w.B
def e := 1+c*w.A/w.n c
def j := c*w.B*w.Z
def h := c*(w.Z+w.I*w.B)-c*w.j c/w.n c
def v := w.e c*(w.V-w.j c/w.n c)
def o := w.n c*w.O-w.h c-c*(w.V-w.j c/w.n c)
def chord := Real.sqrt ((w.o c)^2+4*w.v c)
def roll : Data := ⟨w.q/w.n c,w.A/w.n c,(w.chord c+w.o c)/2,w.B*w.e c,(w.chord c-w.o c)/2⟩
def mat : Matrix2 := ((w.n c,0),(w.j c,w.n c/w.e c))
def vec : Plane := (w.h c,c/w.e c)
def loc (p : Plane) := act (w.mat c) p+w.vec c

theorem roll_O : (w.roll c).O=w.o c := by unfold O roll;dsimp only;ring
theorem roll_V (hv : 0 < w.v c) : (w.roll c).V=w.v c := by
  unfold V roll chord;dsimp only
  linarith only [Real.sq_sqrt (show 0 ≤ (w.o c)^2+4*w.v c by positivity)]
theorem polar (hv : 0 < w.v c) : 0 < (w.roll c).X ∧ 0 < (w.roll c).Y := by
  unfold roll chord;dsimp only
  have h₁ := Real.sq_sqrt (show 0 ≤ (w.o c)^2+4*w.v c by positivity)
  have h₂ := Real.sqrt_nonneg ((w.o c)^2+4*w.v c)
  constructor <;> nlinarith only [h₁,h₂,hv]

theorem roll_zero (hr : w.Roots) : w.roll 0 = w := by
  have hp : w.chord 0=w.X+w.Y := by
    simp only [chord,v,o,n,e,j,h,zero_mul,add_zero,zero_div,sub_zero,one_mul,V,O]
    rw [show (w.X-w.Y)^2+4*(w.X*w.Y)=(w.X+w.Y)^2 by ring,Real.sqrt_sq (add_pos hr.X hr.Y).le]
  simp [roll,hp,o,n,h,e,O]


theorem mat_pos (hn : 0<w.n c) (he : 0<w.e c) : 0 < determinant (w.mat c) := by
  simp [determinant,wedge,mat]
  positivity

theorem loc_x (p : Plane) : (w.loc c p).1=w.n c*p.1+w.j c*p.2+w.h c := by simp [loc,act,mat,vec]
theorem loc_y (p : Plane) : (w.loc c p).2=(w.n c*p.2+c)/w.e c := by simp [loc,act,mat,vec];ring

variable {w c} (hn : 0 < w.n c) (he : 0 < w.e c)
include hn he

theorem loc_L (p : Plane) : (w.roll c).L (w.loc c p)=w.n c*w.L p := by
  rw [L,loc_x,loc_y]
  unfold I Z roll;dsimp only
  field_simp
  unfold h e L j I Z
  field_simp
  unfold n;ring

theorem loc_H (hv : 0<w.v c) (p : Plane) : (w.roll c).H (w.loc c p)=w.n c*w.H p := by
  rw [H,loc_x,loc_y,roll_O,roll_V _ _ hv]
  unfold v o H;field_simp;ring

theorem loc_Q (p : Plane) : normal (w.loc c p)=w.n c/w.e c*(vel (w.alt c) p).2 := by
  rw [normal,loc_x,loc_y,alt_y]
  field_simp
  unfold h e normal L j I Z
  field_simp
  unfold n;ring

theorem loc_a (hr : w.Roots) : w.loc c w.a=(w.roll c).a := by
  apply Prod.ext
  · rw [loc_x];unfold a Chart.pt roll h j I Z;dsimp only
    field_simp [hr.A.ne'];unfold n;ring
  rw [loc_y];unfold a Chart.pt roll;dsimp only
  field_simp [hr.A.ne'];unfold e;field_simp

theorem loc_b (hr : w.Roots) : w.loc c w.b=(w.roll c).b := by
  apply Prod.ext
  · rw [loc_x];unfold b Chart.pt roll h e j I Z;dsimp only
    field_simp [hr.B.ne'];unfold n;ring
  rw [loc_y];unfold b Chart.pt roll;dsimp only
  field_simp [hr.B.ne'];unfold n;ring

omit hn he in
theorem k_eq (u : Data) : u.k=u.B^2+u.q*(u.B^2+u.O*u.B-u.V) := by
  rw [k_formula];unfold O V;ring

omit he in
theorem roll_k (hv : 0<w.v c) : (w.roll c).k=w.e c*(w.k+w.j c/w.n c) := by
  rw [k_eq,roll_O,roll_V _ _ hv,k_eq]
  unfold roll v o h e j I Z;dsimp only
  field_simp
  unfold n;ring

end Chambers.Binest.Data
