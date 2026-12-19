import CrestShare261
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Crest
open FourCycles (Params)
open FourCycles.Confinement (slope slope_deriv c₁ c₂ det_eq)
open Ascend.Basin (Area Patch code form)
variable {p:Params} {y u:ℝ}
namespace Below
variable {m:Plane}
variable {q a c:ℝ}
open Bautin (model)
open Transfer (op)
variable {z:Plane}

def work (p:Params) (a c u:ℝ) (z:Plane):=
  -z.2*(z.2^p.q)^2*(z.2^a-u^a) - c*z.2^p.q*(p.field.eval z).2
theorem fine_work (hy:0<z.2):ContDiffAt ℝ 2 (work p a c u) z:=by
  have hh:ContDiffAt ℝ 2 (fun v:Plane=>v.2^p.q) z:=(power_reg p.q hy).comp z contDiffAt_snd
  have ht:ContDiffAt ℝ 2 (fun v:Plane=>v.2^a) z:=(power_reg a hy).comp z contDiffAt_snd
  have hg:ContDiffAt ℝ 2 (fun v:Plane=>(p.field.eval v).2) z:=by
    unfold FourCycles.Field.eval FourCycles.Poly.eval;fun_prop
  exact ((contDiffAt_snd.neg.mul (hh.pow 2)).mul (ht.sub contDiffAt_const)).sub
    ((contDiffAt_const.mul hh).mul hg)
theorem kinematics (hg:1+2*p.q≠0) (hy:0<z.2):
    z.2*p.field.trace z-(1+2*p.q)*(p.field.eval z).2=(z.2-p.A)*(1+z.2) ∧
    p.q*(p.field.eval z).2^2+z.2*(z.2*(p.field.eval z).1+(z.1-p.field.trace z)*(p.field.eval z).2)
      =z.2^2*p.R z.2:=by
  rw [p.field_eval]
  simp [Params.R,Params.xNull,FourCycles.Field.trace,Params.field,FourCycles.Poly.dx,FourCycles.Poly.dy]
  have hv:1+p.q*2≠0:=by rwa [mul_comm]
  constructor <;>field_simp <;>ring
def charge (q a y:ℝ):=a*(y^q)^2*y^a
theorem power_fee (hg:1+2*p.q≠0) (hy:0<z.2):
    charge p.q a z.2*(p.field.eval z).2+op (model p) (work p a c u) z=
    (z.2-p.A)*(1+z.2)*(z.2^p.q)^2*(z.2^a-u^a) - c*z.2^p.q*z.2*p.R z.2:=by
  let v:=p.field.eval z
  let x:=fun t:ℝ=>z+t • v
  have he:x 0=z:=by simp [x]
  have hv:HasDerivAt x v 0:=by simpa [x] using! ((hasDerivAt_id (0:ℝ)).smul_const v).const_add z
  have ht:=((fine_work (p:=p) (a:=a) (c:=c) (u:=u) hy).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hv he.symm
  have hx:HasDerivAt (fun t=>(x t).2) v.2 0:=hv.snd
  have hw:HasDerivAt (fun t=>(p.field.eval (x t)).2) (v.1*z.2+z.1*v.2) 0:=by
    have hj:HasDerivAt (fun t=>(x t).1) v.1 0:=hv.fst
    simpa only [p.field_eval,he] using! (hj.fun_mul hx).add_const (p.A/(1+2*p.q))
  have hb (r:ℝ):HasDerivAt (fun t=>(x t).2^r) ((r*z.2^r/z.2)*v.2) 0:=
    (power r hy).comp_of_eq 0 hx (congrArg Prod.snd he).symm
  have hf:=ht.unique (((hx.neg.fun_mul ((hb p.q).fun_pow 2)).fun_mul ((hb a).sub_const (u^a))).sub
    (((hb p.q).const_mul c).fun_mul hw))
  simp only [he,Pi.neg_apply] at hf
  have hv':vel (model p) z=v:=(field_eval ..).symm
  have hz':tr (model p) z=p.field.trace z:=(field_trace ..).symm
  rw [op,hv',hz',hf]
  obtain ⟨h₁,h₂⟩:=kinematics hg hy
  unfold charge work v
  linear_combination (norm := (field_simp;ring)) (z.2^p.q)^2*(z.2^a-u^a)*h₁ - c*z.2^p.q/z.2*h₂
end Below
end Chambers.Crest