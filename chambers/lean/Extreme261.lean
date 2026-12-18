import DulacBoundary261
import WeakRows261

/-! In the quadratic node chart with second component xy+1, use
the projective coordinates (U,X) = (x,1)/(-y). They are regular
at infinity away from the two horizontal nodes. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Extreme
open FourCycles (wedge)

structure Params where
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  j : ℝ

def form (p : Params) : Coeff := ![p.j,p.d,p.e,2,p.b,p.c,1,0,0,0,1,0]
def R (p : Params) (x : ℝ) := 2*x^4+p.d*x^3+(p.j-p.b)*x^2-p.e*x+p.c
def T (p : Params) (x : ℝ) := 5*x^2+p.d*x-p.b
def G (p : Params) (u : Plane) : Plane :=
  (u.1^2-p.b*u.1+p.c+p.d*u.1*u.2-p.e*u.2+p.j*u.2^2+u.1*u.2^2, u.2*(u.2^2-u.1))
def A (p : Params) (u : Plane) :=
  u.2*u.1+2/3*u.2^3+p.d/2*u.2^2-p.b*u.2
def density (p : Params) (l : ℝ) (u : Plane) := -u.2 * Real.exp (l * A p u)
def force (p : Params) (l : ℝ) (u : Plane) := density p l u • G p u
def chart (z : Space) : Plane := (z.1.1 / (-z.1.2), z.2 / (-z.1.2))

variable {p : Params} {z : ℝ → Space} {u : Space} {t l : ℝ} {m : Plane}

theorem smooth (p : Params) (l : ℝ) : ContDiff ℝ 1 (force p l) := by
  unfold force density A G
  fun_prop

theorem chart_cont (h : u.1.2 ≠ 0) : ContinuousAt chart u := by
  unfold chart; fun_prop (disch := simpa using h)

theorem rate (h : Trajectory (form p) z) (hn : (z t).1.2 ≠ 0) :
    HasDerivAt (chart ∘ z) (-(z t).1.2 • G p (chart (z t))) t := by
  have hx := Lyap.Xrate (h.ode t)
  have hy := (Lyap.Yrate (h.ode t)).neg
  have hw := Lyap.Wrate (h.ode t)
  apply ((hx.div hy (neg_ne_zero.mpr hn)).prodMk (hw.div hy (neg_ne_zero.mpr hn))).congr_deriv
  ext <;> simp [chart,G,compact,hom,form] <;> field_simp <;> ring

theorem orient (h : m.2 ≠ 0) (hu : u.1.2 ≠ 0) :
    wedge (chart u - chart (m,1)) (-u.1.2 • G p (chart u)) =
      wedge (Sense.vector m u) (hom (form p) u.1 u.2) / (u.1.2^2 * (-m.2)) := by
  simp [wedge,chart,G,Sense.vector,hom,form]
  field_simp
  ring

private theorem deriv (p : Params) (l : ℝ) (u v : Plane) :
    fderiv ℝ (force p l) u v =
    density p l u • ((2*u.1-p.b+p.d*u.2+u.2^2)*v.1+
      (p.d*u.1-p.e+2*(p.j+u.1)*u.2)*v.2, (3*u.2^2-u.1)*v.2-u.2*v.1) +
     ((-v.2 - u.2*l*(u.2*v.1 + (u.1+2*u.2^2+p.d*u.2-p.b)*v.2)) *
       Real.exp (l*A p u)) • G p u := by
  let y := Flux.ray u v
  have ho : y 0 = u := by simp [y,Flux.ray]
  have h : HasDerivAt y v 0 := Flux.ray_deriv _ _ _
  have a : HasDerivAt (fun s => (y s).1) v.1 0 := h.fst
  have b : HasDerivAt (fun s => (y s).2) v.2 0 := h.snd
  have hr := (((b.mul a).add ((b.pow 3).const_mul (2/3))).add
    ((b.pow 2).const_mul (p.d/2))).sub (b.const_mul p.b)
  have hs := b.neg.mul (hr.const_mul l).exp
  have hg := (((((((a.pow 2).sub (a.const_mul p.b)).add_const p.c).add
    ((a.const_mul p.d).mul b)).sub (b.const_mul p.e)).add
    ((b.pow 2).const_mul p.j)).add (a.mul (b.pow 2))).prodMk (b.mul ((b.pow 2).sub a))
  have hd := ((smooth p l).differentiable one_ne_zero (y 0)).hasFDerivAt
  have hi := (hd.comp_hasDerivAt 0 h).unique (hs.smul hg)
  simp only [ho] at hi
  rw [hi]
  ext <;> simp [ho,density,A,G] <;> ring

theorem divergence (p : Params) (l : ℝ) (u : Plane) :
    Flux.div (force p l) u = density p l u * (T p u.2 + l * u.2 * R p u.2) := by
  rw [Flux.div,Flux.trace,deriv,deriv]
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst_add,Prod.snd_add,density,G,T,R]
  ring

end Chambers.Extreme
