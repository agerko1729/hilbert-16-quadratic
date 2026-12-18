import DivisorGauge261

/-! A cubic divisor and an exact positive-definiteness test
for its quartic weighted divergence. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Divisor
variable {f : Coeff}

structure Cubic where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  j : ℝ
  k : ℝ
  l : ℝ
  m : ℝ

namespace Cubic
variable (P : Cubic)

def lin (x y : ℝ) := P.a*x+P.b*y
def quad (x y : ℝ) := P.c*x^2+P.d*(x*y)+P.e*y^2
def top (x y : ℝ) := P.j*x^3+P.k*(x^2*y)+P.l*(x*y^2)+P.m*y^3
def U (z : Space) := z.2^3 + P.lin z.1.1 z.1.2*z.2^2 +
  P.quad z.1.1 z.1.2*z.2 + P.top z.1.1 z.1.2
def X (x y w : ℝ) := P.a*w^2+(2*P.c*x+P.d*y)*w+3*P.j*x^2+2*P.k*x*y+P.l*y^2
def Y (x y w : ℝ) := P.b*w^2+(P.d*x+2*P.e*y)*w+P.k*x^2+2*P.l*x*y+3*P.m*y^2
def W (x y w : ℝ) := 3*w^2+2*P.lin x y*w+P.quad x y

theorem smooth : ContDiff ℝ 1 P.U := by unfold U lin quad top; fun_prop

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
  have h₁ := (x.const_mul P.a).fun_add (y.const_mul P.b)
  have h₂ := (((x.pow 2).const_mul P.c).fun_add ((x.fun_mul y).const_mul P.d)).fun_add
    ((y.pow 2).const_mul P.e)
  have h₃ := ((((x.pow 3).const_mul P.j).fun_add (((x.pow 2).fun_mul y).const_mul P.k)).fun_add
    ((x.fun_mul (y.pow 2)).const_mul P.l)).fun_add ((y.pow 3).const_mul P.m)
  have h' := (((w.pow 3).fun_add (h₁.fun_mul (w.pow 2))).fun_add (h₂.fun_mul w)).fun_add h₃
  have h := hd.unique h'
  rw [h]
  simp [X,Y,W,lin,quad,he]
  ring

theorem euler (z : Space) : fderiv ℝ P.U z z = 3 * P.U z := by
  rw [P.D]
  unfold X Y W U lin quad top
  ring

theorem ray {v : Plane} (h₁ : 0 ≤ P.lin v.1 v.2) (h₂ : 0 ≤ P.quad v.1 v.2)
    (h₃ : 0 ≤ P.top v.1 v.2) : ∀ t ≥ (0:ℝ), 0 < P.U (t • v,1) := by
  intro t ht
  rw [show P.U (t • v,1) = 1+t*P.lin v.1 v.2+t^2*P.quad v.1 v.2+t^3*P.top v.1 v.2 by
    simp [U,lin,quad,top]; ring]
  positivity

def gauge {b : ℝ} (hz : vel f 0 = 0) (ht : tr f 0 = 0) (hb : b ≠ 0)
    (hp : ∀ z, z.1 ≠ 0 → 0 < psi f b P.U z) : Gauge f where
  U := P.U
  b := b
  dim := 3
  ne := hb
  origin := hz
  weak := ht
  value := by simp [U,lin,quad,top]
  smooth := P.smooth
  euler := P.euler
  pos := hp

end Cubic

structure Quartic where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ

namespace Quartic
variable (Q : Quartic)

def value (p : Plane) := Q.a*p.1^4+Q.b*p.1^3*p.2+Q.c*p.1^2*p.2^2+Q.d*p.1*p.2^3+Q.e*p.2^4
def B (t : ℝ) := Q.a*(Q.c-2*t)-(Q.b/2)^2
def D (t : ℝ) := Q.a*Q.d/2-(Q.b/2)*t
def E (t : ℝ) := Q.a*Q.e-t^2

theorem positive {t : ℝ} (ha : 0 < Q.a) (hb : 0 < Q.B t)
    (hd : (Q.D t)^2 < Q.B t*Q.E t) (p : Plane) (hn : p ≠ 0) : 0 < Q.value p := by
  have he : (Q.a*Q.B t)*Q.value p = Q.B t*(Q.a*p.1^2+Q.b/2*p.1*p.2+t*p.2^2)^2 +
      (Q.B t*p.1*p.2+Q.D t*p.2^2)^2 + (Q.B t*Q.E t-(Q.D t)^2)*p.2^4 := by
    unfold B D E value
    ring
  by_cases hy : p.2 = 0
  · have hx : p.1 ≠ 0 := fun he => hn (Prod.ext he hy)
    simp only [value,hy,zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),
      zero_pow (by decide : 4 ≠ 0),mul_zero,add_zero]
    positivity
  have ht : 0 < Q.B t*Q.E t-(Q.D t)^2 := sub_pos.mpr hd
  apply pos_of_mul_pos_right _ (mul_pos ha hb).le
  rw [he]
  positivity

end Quartic
end Chambers.Divisor
