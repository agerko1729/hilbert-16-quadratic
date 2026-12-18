import StressAdvance261
/-! Derivatives of the continuation barriers in
tangent coordinates on a fixed divergence slice. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd.Stress
open SecPair.Base
open Bench (bias lamp)
variable (P : SecPair.Base) (s : Diff)

def N := lamp P (mid P)*(mid P-P.r)
def drift := lamp P (mid P)*r' P s+s.C*(3*mid P*(mid P-P.r)-1-mid P^2)
theorem transfer (hr : root P≠0) :
    N P*g' P s=12*sample P s (mid P)+gap P*drift P s := by
  have hh:=motion P s hr
  unfold N drift lamp g' gap sample lead mix tail mid x' u' Diff.B bias d a SecWeak.A at *
  linear_combination 4*((P.x+P.r)*P.x/2+1-(P.v+1-P.u-P.x*P.r)-2*P.v)*hh

def quadratic (a b c t : ℝ) := a+t*b+t^2*c
theorem poly (a b c : ℝ) : HasDerivAt (quadratic a b c) b 0 := by
  unfold quadratic
  apply ((((hasDerivAt_id' (0:ℝ)).mul_const b).const_add a).add (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const c)).congr_deriv;simp

theorem vary_a : HasDerivAt (fun t=>(line P s t).a) (a' P s) 0 := by
  suffices (fun t=>(line P s t).a)=quadratic P.a (a' P s) (-2*x' P s*r' P s/3) by rw [this];exact poly ..
  funext t;rw [peg];unfold quadratic sec a' Diff.H;ring
theorem vary_width : HasDerivAt (fun t=>W₀ (line P s t)) (w' P s) 0 := by
  suffices (fun t=>W₀ (line P s t))=quadratic (W₀ P) (w' P s) (2*x' P s*r' P s/3) by rw [this];exact poly ..
  funext t;unfold W₀;rw [peg,show (line P s t).u=P.u+t*u' P s from rfl]
  unfold quadratic sec w' Diff.H;ring
theorem vary_gap : HasDerivAt (fun t=>gap (line P s t)) (g' P s) 0 := by
  suffices (fun t=>gap (line P s t))=quadratic (gap P) (g' P s) (-(x' P s)^2) by rw [this];exact poly ..
  funext t;unfold gap
  rw [show (line P s t).u=P.u+t*u' P s from rfl,show (line P s t).x=P.x+t*x' P s from rfl]
  unfold quadratic g';ring
theorem vary_seat : HasDerivAt (fun t=>landing (line P s t)) (y' P s) 0 := by
  suffices (fun t=>landing (line P s t))=quadratic (landing P) (y' P s) (x' P s*r' P s/3) by rw [this];exact poly ..
  funext t
  have he (q:SecPair.Base) : landing q=1+q.v-q.u:=by rw [Inject.vval];unfold landing;ring
  rw [he,he,correction,show (line P s t).u=P.u+t*u' P s from rfl]
  unfold quadratic sec y' Diff.H;ring
theorem vary_trace : HasDerivAt (fun t=>(line P s t).d) s.C 0 := by
  simp only [trace]
  simpa using ((hasDerivAt_id' (0:ℝ)).mul_const s.C).const_add P.d
theorem vary_first (hr : root P≠0) : HasDerivAt (fun t=>(line P s t).first) (f' P s) 0 := by
  have he (Q : SecPair.Base) : Q.first=(1+Q.v)*Q.d+(-Q.r*Q.u)*bias Q := by
    rw [first_eq];unfold landing;rw [Inject.vval];ring
  have hx (t:ℝ) : 1+(line P s t).v=quadratic (1+P.v) s.H (x' P s*r' P s/3) t:=by
    rw [correction];unfold quadratic sec Diff.H;ring
  have hy (t:ℝ) : -(line P s t).r*(line P s t).u=quadratic (-P.r*P.u) s.B (-r' P s*u' P s) t:=by
    rw [base_sec _ _ _ hr];simp [quadratic,sec,Diff.B,Diff.C,Diff.W];ring
  simp only [he,hx,hy,fixed]
  apply (((poly _ _ _).mul (vary_trace P s)).add ((poly _ _ _).mul_const _)).congr_deriv
  rw [start];unfold f' lead tail Diff.B quadratic bias;ring

theorem vary_prod {F G : SecPair.Base→ℝ} {f g : ℝ}
    (h : HasDerivAt (fun t=>F (line P s t)) f 0) (k : HasDerivAt (fun t=>G (line P s t)) g 0) :
    HasDerivAt (fun t=>F (line P s t)*G (line P s t)) (f*G P+F P*g) 0 := by
  apply (h.mul k).congr_deriv;rw [start]
end Chambers.Fence.Crowd.Stress
