/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/

import HingeGustWork261
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge.Ore
namespace Gust
open FourCycles

variable {p:Vec} {a:Plane} {c x:ℝ}
theorem tipped_increases 
    (hp : 0<((tilted p c).eval (launch a x)).2)
    (he' : (tilted p c).eval a=0) (r : Confinement.HasRay (tilted p c) a x)
    (h0 : a=0) (hd:0<d p) : 0<deriv (fun t => tippedGap p a (t,x)) c := by
  obtain ⟨T,hT,z,H,h₀,_,_,hf⟩ := r.chart he'
  let d := fun t => tippedData p a (t,x)
  let E := Confinement.enter ∘ d
  let τ := H.time ∘ E
  let f := fun w : Plane => a + H.flow (E w.1,w.2)
  have e₀ : E c = (Flow.coefficients ((tilted p c).about a),z 0) := by
    simp [E,d,tippedData,Confinement.enter,Confinement.aboutCoeff,h₀]
  have ht₀ : τ c = T := by simp only [τ,Function.comp_apply,e₀,H.time_eq]
  have dD : ContDiff ℝ ω d := (tipped_smooth p a).comp (contDiff_id.prodMk contDiff_const)
  have dE : ContDiff ℝ ω E := Confinement.enter_smooth.comp dD
  have ht := H.analytic_time
  have hg := H.regular
  rw [←e₀] at hg ht
  have dg := dE.continuous.continuousAt.eventually hg
  have dt : DifferentiableAt ℝ τ c := (ht.comp dE.contDiffAt.analyticAt).differentiableAt
  have dd : DifferentiableAt ℝ (fun t => tippedGap p a (t,x)) c :=
    (tipped_regular_ray he' r).1.differentiableAt.comp (f := fun t : ℝ => (t,x)) c
      (differentiableAt_id.prodMk (differentiableAt_const _))
  have sub : Icc 0 (τ c) ⊆ Ioo (-H.δ) (T+H.δ) := by
    rw [ht₀]
    exact fun t h => ⟨by linarith [h.1,H.pos],by linarith [h.2,H.pos]⟩
  refine positive (f := f) (ht₀.symm ▸ hT) dt dd
    h0 r.pos (by simpa [tippedGap] using r.pos') hd hp ?_ ?_ ?_ ?_
  · filter_upwards [dg] with t h
    exact congrArg (a + ·) h.1
  · have hed : ((Flow.coefficients (tilted p c),a),x) = d c := rfl
    rw [hed] at hf
    filter_upwards [dD.continuous.continuousAt.eventually hf] with t ht
    have heq : H.flow (E t,τ t) = (rayReturn (tilted p t) a x,0) := by
      simpa only [d,tippedData,Flow.field_coefficients,E,τ,Function.comp_apply] using ht.2
    simp [f,heq,launch,tippedGap]
  · intro t h
    have hu : ContDiff ℝ ω (fun v : Plane => (E v.1,v.2)) :=
      (dE.comp contDiff_fst).prodMk contDiff_snd
    exact contDiffAt_const.add
      ((hg.self_of_nhds.2 t (sub h)).1.contDiffAt.comp (c,t) (hu.of_le (by simp)).contDiffAt)
  intro t h
  filter_upwards [prod_mem_nhds dg (isOpen_Ioo.mem_nhds (sub h))] with w hw
  have hv := (hw.1.2 _ hw.2).2
  change HasDerivAt _ (((tilted p w.1).about a).eval (H.flow (E w.1,w.2))) w.2 at hv
  rw [Field.eval_about] at hv
  exact hv.const_add a


theorem increasing (hd:0<d p) (hx:Confinement.HasRay (tilted p c) 0 x):
    0<deriv (fun t=>gap (coeff p t) 0 x) c:=
  tipped_increases ((axis ..).line _ hx.pos) (axis ..).1.1 hx rfl hd
theorem strict {x s t:ℝ} (hd:0<d p) (hs:s<t)
    (hh:∀u∈Icc s t,Confinement.HasRay (tilted p u) 0 x):
    gap (coeff p s) 0 x<gap (coeff p t) 0 x:=by
  let P:=fun t=>gap (coeff p t) 0 x
  have hv(u) (hu:u∈Icc s t):0<deriv P u:=increasing hd (hh u hu)
  have ha:ContinuousOn P (Icc s t):=fun _ ht=>(differentiableAt_of_deriv_ne_zero (hv _ ht).ne').continuousAt.continuousWithinAt
  exact strictMonoOn_of_deriv_pos (convex_Icc ..) ha (fun _ ht=>hv _ (interior_subset ht)) ⟨le_rfl,hs.le⟩ ⟨hs.le,le_rfl⟩ hs

end Gust
end Chambers.Hinge.Ore