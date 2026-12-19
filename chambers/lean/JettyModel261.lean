import JettyScale261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Jetty
open FourCycles (Params launch markRay rayReturn)
open FourCycles.Confinement (HasRay)
open Wheel Lag Lift
variable {f g:Coeff} {m:Plane} {S K:Set Plane} {D J d:ℝ} {z:ℝ→Space}
open Ascend.Basin (Area Patch code form)
open Ascend.Basin.Turn (central)
variable {p:Params} {r:ℝ}
def pole (m:Plane) (d r:ℝ):Plane:=(r*(m.1+d),r*m.2)
def fielded (p:Params) (m:Plane) (d r:ℝ):Params:=
  let x:=(pole m d r).1
  let y:=(pole m d r).2
  let A:=r^2*alpha p m d
  let e:=r*(p.e-d)
  ⟨p.q,p.C,A,e,-(p.q*x^2+(1-A)*x+x*y+p.C*y^2+e*y)⟩
theorem origin (he:p.field.eval m=0):fielded p m 0 1=p:=by
  have hx:=congrArg Prod.fst he
  simp [Params.field,FourCycles.Field.eval,FourCycles.Poly.eval] at hx
  have hu: -(p.q*m.1^2+(1-p.A)*m.1+m.1*m.2+p.C*m.2^2+p.e*m.2)=p.j:=by
    linear_combination -hx
  simp only [fielded,pole,alpha,one_pow,one_mul,mul_zero,zero_mul,sub_zero,add_zero,hu]
theorem pole_zero (he:p.field.eval m=0) (hn:1+2*p.q≠0) (d r:ℝ):
    (fielded p m d r).field.eval (pole m d r)=0:=by
  have hx:=congrArg Prod.snd he
  simp [Params.field,FourCycles.Field.eval,FourCycles.Poly.eval] at hx
  have hh:1+p.q*2≠0:=by rwa [mul_comm]
  apply Prod.ext <;>simp [Params.field,FourCycles.Field.eval,FourCycles.Poly.eval,fielded,pole,alpha]
  · ring
  field_simp at hx ⊢
  linear_combination r^2*hx
theorem Measure.vel (h:Measure p m d r) (x:Plane):
    Chambers.vel (central (fielded p m d r) (pole m d r)) (r • x)=r^2 • Chambers.vel (bias (central p m) d) x:=by
  rw [bias_vel]
  have he:=h.eqn
  apply Prod.ext <;>simp [Chambers.vel,hom,central,fielded,pole]
  · unfold beta at he;linear_combination r*x.1*he
  ring
theorem limit (he:p.field.eval m=0) (ha:0<p.A):
    Tendsto (fun d=> (code (fielded p m d (factor p m d)),pole m d (factor p m d))) (𝓝 0) (𝓝 (code p,m)):=by
  have hc:Continuous (fun v:ℝ×ℝ=>(code (fielded p m v.1 v.2),pole m v.1 v.2)):=by
    simp only [code,Ascend.base,fielded,pole,alpha];fun_prop
  have hv:=(hc.tendsto (0,1)).comp (tendsto_id.prodMk_nhds (approx (m:=m) ha).1)
  simpa only [Function.comp_def,id_eq,origin he,show pole m 0 1=m by simp [pole]] using hv
end Chambers.Jetty