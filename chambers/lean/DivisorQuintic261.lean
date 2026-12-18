import DivisorCube261

/-! Exact fifth-degree divisor with a degree-six weighted divergence.
A sextic is certified by a cubic square plus a positive quartic
times a coordinate square. -/
open Set Filter Function
noncomputable section
namespace Chambers.Divisor
variable {f : Coeff}

structure Quintic where
  low : Cubic
  mid : Quartic
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  k : ℝ

namespace Quintic
variable (P : Quintic)

def top (x y : ℝ) := P.a*x^5 + P.b*(x^4*y) + P.c*(x^3*y^2) +
  P.d*(x^2*y^3) + P.e*(x*y^4) + P.k*y^5
def U (z : Space) := z.2^2*P.low.U z + z.2*P.mid.value z.1 + P.top z.1.1 z.1.2
def X (x y w : ℝ) := w^2*P.low.X x y w +
  w*(4*P.mid.a*x^3+3*P.mid.b*x^2*y+2*P.mid.c*x*y^2+P.mid.d*y^3)+
  5*P.a*x^4+4*P.b*x^3*y+3*P.c*x^2*y^2+2*P.d*x*y^3+P.e*y^4
def Y (x y w : ℝ) := w^2*P.low.Y x y w +
  w*(P.mid.b*x^3+2*P.mid.c*x^2*y+3*P.mid.d*x*y^2+4*P.mid.e*y^3)+
  P.b*x^4+2*P.c*x^3*y+3*P.d*x^2*y^2+4*P.e*x*y^3+5*P.k*y^4
def W (x y w : ℝ) := 2*w*P.low.U ((x,y),w)+w^2*P.low.W x y w+P.mid.value (x,y)

theorem smooth : ContDiff ℝ 1 P.U := by
  have h := P.low.smooth
  unfold U Quartic.value top
  fun_prop

theorem D (z u : Space) :
    fderiv ℝ P.U z u = P.X z.1.1 z.1.2 z.2 * u.1.1 +
      P.Y z.1.1 z.1.2 z.2 * u.1.2 + P.W z.1.1 z.1.2 z.2 * u.2 := by
  let r := fun t : ℝ => z+t • u
  have hr : HasDerivAt r u 0 := by simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add z
  have he : r 0 = z := by simp [r]
  have hd := (P.smooth.differentiable one_ne_zero z).hasFDerivAt.comp_hasDerivAt_of_eq 0 hr he.symm
  have x := Lyap.Xrate hr
  have y := Lyap.Yrate hr
  have w := Lyap.Wrate hr
  have h₃ := (P.low.smooth.differentiable one_ne_zero z).hasFDerivAt.comp_hasDerivAt_of_eq 0 hr he.symm
  have h₄ := (((((x.pow 4).const_mul P.mid.a).fun_add (((x.pow 3).const_mul P.mid.b).fun_mul y)).fun_add
    (((x.pow 2).const_mul P.mid.c).fun_mul (y.pow 2))).fun_add
    ((x.const_mul P.mid.d).fun_mul (y.pow 3))).fun_add ((y.pow 4).const_mul P.mid.e)
  have h₅ := ((((((x.pow 5).const_mul P.a).fun_add (((x.pow 4).fun_mul y).const_mul P.b)).fun_add
    (((x.pow 3).fun_mul (y.pow 2)).const_mul P.c)).fun_add
    (((x.pow 2).fun_mul (y.pow 3)).const_mul P.d)).fun_add
    ((x.fun_mul (y.pow 4)).const_mul P.e)).fun_add ((y.pow 5).const_mul P.k)
  have hh := hd.unique ((((w.pow 2).fun_mul h₃).fun_add (w.fun_mul h₄)).fun_add h₅)
  rw [hh,P.low.D]
  simp [X,Y,W,Quartic.value,he]
  ring

theorem euler (z : Space) : fderiv ℝ P.U z z = 5 * P.U z := by
  rw [P.D]
  unfold X Y W U top Cubic.X Cubic.Y Cubic.W Cubic.U Cubic.lin Cubic.quad Cubic.top Quartic.value
  ring

theorem scales (z : Space) (k : ℝ) : P.U (k • z) = k^5*P.U z := by
  simp [U,top,Cubic.U,Cubic.lin,Cubic.quad,Cubic.top,Quartic.value]; ring

theorem ray {v : Plane} (h : ∀ w ≥ (0:ℝ), 0 < P.U (v,w)) :
    ∀ t ≥ (0:ℝ), 0 < P.U (t • v,1) := by
  intro t ht
  rcases eq_or_lt_of_le ht with rfl|ht
  · simp [U,top,Cubic.U,Cubic.lin,Cubic.quad,Cubic.top,Quartic.value]
  have hh : (t • v, (1:ℝ)) = t • (v,t⁻¹) := by simp [ht.ne']
  rw [hh,P.scales]
  exact mul_pos (pow_pos ht _) (h _ (inv_pos.mpr ht).le)

def gauge {b : ℝ} (hz : vel f 0 = 0) (ht : tr f 0 = 0) (hb : b ≠ 0)
    (hp : ∀ z, z.1 ≠ 0 → psi f b P.U z < 0) : Gauge f where
  U := -P.U
  b := b
  dim := 5
  ne := hb
  origin := hz
  weak := ht
  value := by simp [U,top,Cubic.U,Cubic.lin,Cubic.quad,Cubic.top,Quartic.value]
  smooth := P.smooth.neg
  euler z := by simp [fderiv_neg,P.euler]
  pos z hn := by
    have hh := hp z hn
    unfold psi at hh ⊢
    simp [fderiv_neg]; linarith

end Quintic

structure Sextic where
  A : ℝ
  B : ℝ
  C : ℝ
  D : ℝ
  Q : Quartic

namespace Sextic
variable (P : Sextic)

def value (p : Plane) := P.A*(p.1^3+P.B*p.1^2*p.2+P.C*p.1*p.2^2+P.D*p.2^3)^2+
    p.2^2*P.Q.value p

theorem positive {t : ℝ} (h : 0 < P.A) (ha : 0 < P.Q.a) (hb : 0 < P.Q.B t)
    (hd : (P.Q.D t)^2 < P.Q.B t*P.Q.E t) (p : Plane) (hn : p ≠ 0) : 0 < P.value p := by
  have hp := P.Q.positive ha hb hd p hn
  by_cases hy : p.2 = 0
  · have hx : p.1 ≠ 0 := fun he => hn (Prod.ext he hy)
    simp [value,hy]
    positivity
  unfold value
  positivity

end Sextic
end Chambers.Divisor
