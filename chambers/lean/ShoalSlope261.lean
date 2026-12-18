import ShoalGapJet261
/-! Positive derivative of the divided return
    in the first focus parameter. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal
open Fade (Quint score axis Domain tower canvas cap ink paint above alpha_paint is_tower)

open FourCycles Confinement
variable {u v:Site} {a:Site→Plane} {f:Coeff} {x:ℝ}
open ChamberWeakWall (Wall)
variable {p:Params} {z:Space}
namespace Patch
open RootsChart (coeff cut Smooth cut_smooth)
def rho (p:Params):=2*Real.pi*p.A*(1+p.A)^2*p.k*p.f p.p/(8*Focus.w p^5)
theorem rho_pos (hf:Focus.Weak p) (hh:p.p<p.k):0<rho p:=by
  have hp:=hf.pos
  have hk:=hf.kp
  have hl:=sub_pos.mpr hh
  have hn:0<1-p.p:=by rw [sub_pos,Params.p,div_lt_one (by positivity)];linarith only []
  have hw:=hf.wp
  unfold rho Params.f;positivity
theorem balance {w:Face} (hd:Domain w.1) (hf:Focus.Weak (decode (page w))):
    (decode (page w)).θ-(decode (page w)).β*(decode (page w)).f (decode (page w)).p=
    (w.2-ink w.1)*(decode (page w)).f (decode (page w)).p:=by
  let p:=decode (page w)
  let g:=decode (tower w.1)
  have hp:=p.interpolate_e hf.pos hf.den.ne'
  have hg:=g.interpolate_e hd.wall.apos hd.wall.q2.ne'
  rw [hf.zero,sub_zero] at hp
  rw [hd.wall.zero,sub_zero] at hg
  change w.2=Fade.M p*(1-p.A)-p.β at hp
  change ink w.1=Fade.M p*(1-p.A)-g.β at hg
  have he:w.2-ink w.1=g.β-p.β:=by linarith only [hp,hg]
  have ht:p.θ=g.β*p.f p.p:=hd.wall.cubic
  change p.θ-p.β*p.f p.p=(w.2-ink w.1)*p.f p.p
  rw [he,ht];ring
variable (k:Peak v a) (hq:Quint v) (H:Signed (decode v).field (a v))
include k hq
theorem linear:∀ᶠ w in 𝓝 (base v),W H (w,0)=(w.2-ink w.1)*rho (decode (page w)):=by
  filter_upwards [weakjet k hq H,sheet k hq] with w hj hw
  let p:=decode (page w)
  have he:=hw.2.1.d4_algebra
  rw [balance hw.2.2 hw.2.1] at he
  have hi:0<Focus.w p:=hw.2.1.wp
  rw [hj.2]
  change 2*Real.pi/Focus.w p*(Focus.w p/Focus.w p^2*Focus.d4 (Focus.modes p))=(w.2-ink w.1)*rho p
  change 8*Focus.w p^3*Focus.d4 (Focus.modes p)=p.A*(1+p.A)^2*p.k*((w.2-ink w.1)*p.f p.p) at he
  unfold rho;field_simp
  linear_combination he
theorem matchesE:ink (axis v)=v.2.2.1:=congrArg (fun w:Site=>w.2.2.1) (is_tower (proper k.well k.excess hq).1)
theorem W_base:W H (base v,0)=0:=by
  rw [(linear k hq H).self_of_nhds,base,matchesE k hq,sub_self,zero_mul]
theorem slope:0<deriv (fun e=>W H ((axis v,e),0)) v.2.2.1:=by
  let e:=v.2.2.1
  let g:=fun t=>decode (page (axis v,t))
  have hg:g e=decode v:=congrArg decode (at_base k hq)
  have hf:Focus.Weak (g e):=hg.symm ▸ (focus k hq.1).2
  have hc:ContinuousAt (fun t:ℝ=>(axis v,t)) e:=by fun_prop
  have hi:(fun t=>W H ((axis v,t),0)) =ᶠ[𝓝 e] (fun t=>(t-e)*rho (g t)):=by
    filter_upwards [hc.eventually (linear k hq H)] with t ht
    exact ht.trans (by rw [matchesE k hq])
  have hd:DifferentiableAt ℝ (fun t=>Focus.w (g t)) e:=by
    have hs:DifferentiableAt ℝ (fun t=>(g t).field.det (Focus.mark (g t))) e:=by
      simp only [g,page,form,paint,axis,decode,Params.field,FourCycles.Field.det,
        FourCycles.Poly.dx,FourCycles.Poly.dy,Focus.mark,Params.t]
      fun_prop
    exact hs.sqrt hf.det.ne'
  have hh:DifferentiableAt ℝ (fun t=>rho (g t)) e:=by
    have hv:=hf.wp
    change DifferentiableAt ℝ (fun t=>2*Real.pi*(decode v).A*(1+(decode v).A)^2*(decode v).k*
      (decode v).f (decode v).p/(8*Focus.w (g t)^5)) e
    fun_prop (disch:=positivity)
  have ha:=((((hasDerivAt_id' e).sub_const e).fun_mul hh.hasDerivAt).congr_of_eventuallyEq hi).deriv
  rw [ha,one_mul,sub_self,zero_mul,add_zero,hg]
  exact rho_pos (focus k hq.1).2 (proper k.well k.excess hq).1.ceiling
end Patch

end Chambers.Sct.Jump.Shoal
