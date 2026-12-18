import BinestSlide261

/-! The inward determinant under the affine map fixing the
two upper equilibria reduces to a nonnegative quadratic form. -/
noncomputable section
namespace Chambers.Binest.Data
open Chambers.Affine

def quad (r B Y K y u v : ℝ) :=
    (1+K*y^2)*u^2+(-2-r*(B+Y)*y+(r-1)*K*y^2)*u*v+(1+r*B*y)*(1+r*Y*y)*v^2

theorem quad_nonneg {r B Y K y : ℝ} (hr : 1 ≤ r) (hb : 0 < B) (hy : 0 < Y)
    (hk : r*(B-Y)^2 < K) (h₀ : (r-1)^2*K ≤ 4*r^2*B*Y) (ha : 0 ≤ y) (u v : ℝ) :
    0 ≤ quad r B Y K y u v := by
  have hp := zero_lt_one.trans_le hr
  have hK := (mul_nonneg hp.le (sq_nonneg _)).trans_lt hk
  have hh : 0 ≤ 4*r*K-r^2*(B-Y)^2 := by
    linarith only [mul_lt_mul_of_pos_left hk hp,mul_pos hp hK]
  have he : 0 ≤ 4*r^2*B*Y*K-(r-1)^2*K^2 := by
    linarith only [mul_le_mul_of_nonneg_right h₀ hK.le]
  let a := 1+K*y^2
  let b := -2-r*(B+Y)*y+(r-1)*K*y^2
  let c := (1+r*B*y)*(1+r*Y*y)
  have hd : 0 ≤ 4*a*c-b^2 := by
    have hi : 0 ≤ y^2*((4*r*K-r^2*(B-Y)^2)+2*(r+1)*r*(B+Y)*K*y+(4*r^2*B*Y*K-(r-1)^2*K^2)*y^2) := by positivity
    unfold a b c
    linarith only [hi]
  change 0 ≤ a*u^2+b*u*v+c*v^2
  have ht : 0 < 4*a := by unfold a;positivity
  apply nonneg_of_mul_nonneg_right _ ht
  linarith only [sq_nonneg (2*a*u+b*v),mul_nonneg hd (sq_nonneg v)]

def normal (p : Plane) := 1+p.1*p.2
def tie (w : Data) (y : ℝ) := (1-w.A*y)*(1-w.X*y)
def freePart (w : Data) (y : ℝ) := (1+w.B*y)*(1+w.Y*y)
def speed (w : Data) (y : ℝ) := -2*w.q+w.D*y+w.right*y^2

variable (w : Data) (r : ℝ) (p : Plane)
theorem wall_y : (vel w.wall p).2 = normal p := by simp [wall,vel,form,Chart.rect,hom,normal]
theorem wall_x : p.2^2*(vel w.wall p).1 =
    w.q*(normal p)^2+w.speed p.2*normal p+w.q*w.tie p.2*w.freePart p.2 := by
  simp [wall,vel,form,Chart.rect,hom,normal,speed,tie,freePart,D,E,C,J];ring
theorem stretch_n : normal (w.stretch r p) = r*normal p-(r-1)*w.tie p.2 := by
  simp [stretch,normal,tie,act,frame,delta0];ring
theorem slide_speed (y : ℝ) (hq : w.q ≠ 0) :
    (w.slide r).speed y = r*w.speed y+w.q*(r-1)*(1+w.cost r*y^2+w.tie y)-(r-1)*w.A*w.X*y^2 := by
  rw [speed,slide_right]
  unfold speed cost tie D slide
  dsimp only
  field_simp;ring

set_option maxHeartbeats 1800000 in
theorem rotation (hq : w.q ≠ 0) :
    r*p.2^2*wedge (vel (w.slide r).wall (w.stretch r p)) (act (w.frame r) (vel w.wall p)) =
      w.q*(r-1)*quad r w.B w.Y (w.cost r) p.2 (normal (w.stretch r p)) (w.tie p.2) := by
  let u := w.stretch r p
  let g := w.slide r
  have he := g.wall_x u
  rw [show u.2=p.2 from w.stretch_y r p] at he
  have ht : g.tie p.2=w.tie p.2 := rfl
  have hf : g.freePart p.2=(1+r*w.B*p.2)*(1+r*w.Y*p.2) := rfl
  have ha : g.q=w.q := rfl
  rw [ha,ht,hf,show g.speed p.2 = _ from w.slide_speed r p.2 hq] at he
  change r*p.2^2*wedge (vel g.wall u) (act (w.frame r) (vel w.wall p)) =
      w.q*(r-1)*quad r w.B w.Y (w.cost r) p.2 (normal u) (w.tie p.2)
  calc
    _ = r*(p.2^2*(vel g.wall u).1)*normal p -
      r*normal u*(r*(p.2^2*(vel w.wall p).1)-(r-1)*w.A*w.X*p.2^2*normal p) := by
        simp [wedge,frame,act,wall_y];ring
    _ = _ := by
      rw [he,wall_x,show normal u = _ from w.stretch_n r p]
      unfold quad freePart
      ring

end Chambers.Binest.Data
