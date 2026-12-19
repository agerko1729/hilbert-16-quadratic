/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import InletLap261
/-! The strict comparison for the actual ray return. -/
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Inlet.Hit
open FourCycles (launch rayReturn wedge Field Poly)
open Wheel (peg)
variable {l g:Coeff} {b x T:ℝ} {z:ℝ→Plane}

open FourCycles (Field)
def line (l g:Coeff) (x b t:ℝ):Base:=(l+t • g,x+t*b)
theorem at_zero:line l g x b 0=(l,x):=by simp [line]
theorem velocity:HasDerivAt (line l g x b) (g,b) 0:=by
  have ht:=hasDerivAt_id' (0:ℝ)
  unfold line
  simpa using ((ht.smul_const g).const_add l).prodMk ((ht.mul_const b).const_add x)
theorem descent (hr:Ready (l,x)) (he:vel l 0=0) (hfix:D (l,x)=0) (hv:0<((field l).eval (peg x)).2)
    (hh:Favors l g x b):fderiv ℝ D (l,x) (g,b)<0:=by
  let L:=line l g x b
  have dh:HasDerivAt (D ∘ L) (fderiv ℝ D (l,x) (g,b)) 0:=
    (regular hr he).1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 velocity at_zero.symm
  rw [←dh.deriv]
  obtain ⟨T,hT,z,H,h₀,_,_,hf⟩:=FourCycles.Confinement.HasRay.chart hr ((field_eval _ _).trans he)
  let d:=pack ∘ L
  let E:=FourCycles.Confinement.enter ∘ d
  let τ:=H.time ∘ E
  let f:=fun w:Plane=> (0:Plane) + H.flow (E w.1,w.2)
  have hed:((FourCycles.Flow.coefficients (field l),0),x)=d 0:=by simp [d,L,at_zero,pack]
  have e₀:E 0=(FourCycles.Flow.coefficients ((field l).about 0),z 0):=by
    simp [E,←hed,FourCycles.Confinement.enter,FourCycles.Confinement.aboutCoeff,h₀]
  have ht₀:τ 0=T:=by simp only [τ,comp_apply,e₀,H.time_eq]
  have dD:ContDiff ℝ ω d:=smooth.comp (by unfold L line;fun_prop)
  have dE:ContDiff ℝ ω E:=FourCycles.Confinement.enter_smooth.comp dD
  have ht:=H.analytic_time
  have hg:=H.regular
  rw [←e₀] at hg ht
  have dg:=dE.continuous.continuousAt.eventually hg
  have dt:DifferentiableAt ℝ τ 0:=(ht.comp dE.contDiffAt.analyticAt).differentiableAt
  have sub:Icc 0 (τ 0)⊆Ioo (-H.δ) (T+H.δ):=by
    rw [ht₀]
    exact fun t h=>⟨by linarith only [h.1,H.pos],by linarith only [h.2,H.pos]⟩
  refine negative (f:=f) (ht₀.symm ▸ hT) dt dh.differentiableAt (by simpa [L,at_zero]) hv ?_ ?_ ?_ ?_ hh
  · filter_upwards [dg] with t h
    simpa [f,peg,E,d,pack,L,line,FourCycles.Confinement.enter] using h.1
  · change ∀ᶠ w:FourCycles.Flow.Data × ℝ in 𝓝 ((FourCycles.Flow.coefficients (field l),0),x), _ at hf
    rw [hed] at hf
    filter_upwards [dD.continuous.continuousAt.eventually hf] with t ht
    have heq:H.flow (E t,τ t)=(rayReturn (field (l+t • g)) 0 (x+t*b),0):=by
      simpa only [d,pack,L,line,FourCycles.Flow.field_coefficients,E,τ,Function.comp_apply] using ht.2
    simp [f,heq,peg,L,line,D]
  · intro t h
    have hu:ContDiff ℝ ω (fun v:Plane=>(E v.1,v.2)):=(dE.comp contDiff_fst).prodMk contDiff_snd
    exact contDiffAt_const.add
      ((hg.self_of_nhds.2 t (sub h)).1.contDiffAt.comp (0,t) (hu.of_le (by simp)).contDiffAt)
  intro t h
  filter_upwards [prod_mem_nhds dg (isOpen_Ioo.mem_nhds (sub h))] with w hw
  have hv:=(hw.1.2 _ hw.2).2
  change HasDerivAt _ (((field (l+w.1 • g)).about 0).eval (H.flow (E w.1,w.2))) w.2 at hv
  rw [Field.eval_about] at hv
  exact hv.const_add 0
end Chambers.Sct.Inlet.Hit
