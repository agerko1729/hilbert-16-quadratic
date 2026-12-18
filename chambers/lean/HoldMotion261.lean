import HoldFoot261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold.Wall.Params
variable (p:Params)
def N:=p.i+p.v+p.b
def M:=p.i*p.j*p.B
def det0:=p.k*p.v*p.b
def W:=2*p.b+p.k-p.v+2
def c:=6*p.b*(p.v-p.k)
def e:=p.W*p.b*p.v^2-p.c/2*p.k^2-p.c*p.N/3*p.k
def f:=(p.N-3)*p.k*p.v*p.W
def S:=p.k*(2*p.b-1+p.k)+p.v*(2-p.b-p.v)
def R:=p.k*(2+p.k-p.b)+p.v*(2*p.b-1-p.v)
def A:=2*p.b*p.S/(p.b+p.k)
def T:=2*p.b*p.R/(p.b-p.v)
def di:=p.i*(p.c+p.A)
def dj:=p.j*(p.c-p.T)
def dB:=p.B*(p.T-p.A)
def drive:Params:=(-p.di,p.dj,p.dB)
def path (t:ℝ):Params:=(ramp p.k (-p.di) t,ramp p.v p.dj t,ramp p.b p.dB t)
theorem path₀:p.path 0=p:=by simp [path,ramp,k,v,b]
theorem pathc:Continuous p.path:=by unfold path ramp;fun_prop
theorem path_k:HasDerivAt (fun t=>(p.path t).k) (-p.di) 0:=ramp_rate ..
theorem path_v:HasDerivAt (fun t=>(p.path t).v) p.dj 0:=ramp_rate ..
theorem path_b:HasDerivAt (fun t=>(p.path t).b) p.dB 0:=ramp_rate ..
theorem path_i:HasDerivAt (fun t=>(p.path t).i) p.di 0:=by
  simpa [i] using p.path_k.const_sub 1
theorem path_j:HasDerivAt (fun t=>(p.path t).j) p.dj 0:=p.path_v.const_add 1
theorem path_B:HasDerivAt (fun t=>(p.path t).B) p.dB 0:=p.path_b.const_add 1
structure Track (p:Params):Prop extends Core p where
  order: |p.k| ≤ |p.v|
  trace: 0<p.k*(2*p.i-p.v-p.b)
  sign: p.num≤0
namespace Track
variable {p} (h:Track p)
include h
theorem plus:0<p.b+p.k:=by linarith only [h.order,h.width,neg_le_abs p.k]
theorem minus:0<p.b-p.v:=by linarith only [h.width,le_abs_self p.v]
theorem wind:0<p.W:=by unfold W;linarith only [h.plus,h.minus]
theorem sum:p.di+p.dj+p.dB=p.c*p.N:=by
  unfold di dj dB A T
  field_simp [h.plus.ne',h.minus.ne']
  unfold S R c N i j B;ring
theorem product: -p.di*p.v*p.b+p.k*p.dj*p.b+p.k*p.v*p.dB=2*p.c*p.det0-2*p.e:=by
  unfold di dj dB A T
  field_simp [h.plus.ne',h.minus.ne']
  unfold S R det0 e c N W i j B;ring
theorem dN:HasDerivAt (fun t=>(p.path t).N) (p.c*p.N) 0:=by
  exact ((p.path_i.add p.path_v).add p.path_b).congr_deriv h.sum
omit h in
theorem dM:HasDerivAt (fun t=>(p.path t).M) (2*p.c*p.M) 0:=by
  apply ((p.path_i.mul p.path_j).mul p.path_B).congr_deriv
  simp only [Pi.mul_apply,path₀,M,di,dj,dB];ring
theorem dd:HasDerivAt (fun t=>(p.path t).det0) (2*p.c*p.det0-2*p.e) 0:=by
  apply ((p.path_k.mul p.path_v).mul p.path_b).congr_deriv
  simp only [Pi.mul_apply,path₀];linear_combination h.product
end Track
end Chambers.Sct.Hold.Wall.Params