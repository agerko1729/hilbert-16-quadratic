import NeutralFlux261

/-! This variation fixes a trace-zero zero at height a. Its divergence
is unchanged and its Hamiltonian is the old divergence times the
squared distance to the horizontal line through that zero. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace FourCycles.Retention.Horizontal
def cut (a:ℝ) (p:Plane):=(p.2-a)^2
def direction (F:Field) (a:ℝ) (p:Plane):Plane:=
  (-(divergence F).y*cut a p-2*(p.2-a)*F.trace p,(divergence F).x*cut a p)
def add (F:Field) (d:Affine) (a t:ℝ):Field:=
  ⟨{F.X with
    xy:=F.X.xy-t*(2*d.x)
    yy:=F.X.yy-t*(3*d.y)
    x:=F.X.x+t*(2*a*d.x)
    y:=F.X.y+t*(4*a*d.y-2*d.c)
    c:=F.X.c+t*(2*a*d.c-a^2*d.y)},
   {F.Y with
    yy:=F.Y.yy+t*d.x
    y:=F.Y.y-t*(2*a*d.x)
    c:=F.Y.c+t*(a^2*d.x)}⟩
def perturb (F:Field) (a:ℝ):=add F (divergence F) a
theorem perturb_smooth (F:Field) (a:ℝ):
    ContDiff ℝ ⊤ (fun t=>Flow.coefficients (perturb F a t)):=by
  apply contDiff_pi.mpr;intro i
  fin_cases i <;>simp [Flow.coefficients,perturb,add] <;>fun_prop
@[simp] theorem perturb_zero (F:Field) (a:ℝ):perturb F a 0=F:=by simp [perturb,add]
theorem perturb_eval (F:Field) (a t:ℝ) (z:Plane):
    (perturb F a t).eval z=F.eval z+t • direction F a z:=by
  unfold direction;rw [←divergence_eval]
  ext <;>simp [perturb,add,Field.eval,Poly.eval,Affine.eval,cut] <;>ring
theorem div_fixed (F:Field) (a t:ℝ):divergence (perturb F a t)=divergence F:=by
  simp [divergence,perturb,add];ring_nf
theorem trace_fixed (F:Field) (a t:ℝ) (z:Plane):(perturb F a t).trace z=F.trace z:=by
  rw [←divergence_eval,div_fixed,divergence_eval]
theorem sum (F:Field) (a t s:ℝ):perturb (perturb F a t) a s=perturb F a (t+s):=by
  change add (perturb F a t) _ a s=_
  rw [div_fixed];simp [perturb,add];ring_nf;trivial
def Clear (F:Field) (a:ℝ):=∀p:Plane,p.2=a→(F.eval p).2=0→F.trace p=0
theorem on_line (F:Field) {z:Plane} {a:ℝ} (h:z.2=a) (t:ℝ):
    (perturb F a t).eval z=F.eval z:=by rw [perturb_eval];simp [direction,cut,h]
theorem Clear.fixed {F:Field} {a:ℝ} (h:Clear F a) (t:ℝ):Clear (perturb F a t) a:=by
  intro p hp;rw [on_line _ hp,trace_fixed];exact h p hp
end FourCycles.Retention.Horizontal