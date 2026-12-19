/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import SurgeTrack261
import SurgeCob261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Surge
open FourCycles (DoubleParams)
variable {p:DoubleParams} {q C:ℝ} {m:Plane} {r:Slice}
open FourCycles Confinement One.Stable Ascend
variable {f:Coeff} {x:ℝ} {G:Set Plane}
open Ascend.Basin.Peak (tail tail_le)
open Ascend.Basin.Vale (passes passage pace)
namespace Fold
open Ascend.Basin.Shove (Key)
variable {v:Key} {t:ℝ}
def point (v:Key):=launch v.1.2 v.2
structure Book (v:Key) where
  τ:Key→ℝ
  z:Key×ℝ→Plane
  pos:0<τ v
  analytic:AnalyticAt ℝ τ v
  smooth:AnalyticAt ℝ passage v
  start:∀ᶠ w in 𝓝 v,z (w,0)=point w
  final:∀ᶠ w in 𝓝 v,z (w,τ w)=point w+(passage w,0)
  nice:∀t∈Icc 0 (τ v),ContDiffAt ℝ 2 z (v,t)
  ode:∀t∈Icc 0 (τ v),∀ᶠ w in 𝓝 (v,t),HasDerivAt (fun s=>z (w.1,s)) (vel w.1.1.1 (z w)) w.2
theorem booked (he:(field f).eval m=0) (hx:HasRay (field f) m x):Nonempty (Book ((f,m),x)):=by
  obtain ⟨T,hT,z,H,h₀,_,_,hf⟩ := hx.chart he
  let v:=((f,m),x)
  let d:=fun w:Key=>((Flow.coefficients (field w.1.1),w.1.2),w.2)
  let E:=Confinement.enter ∘ d
  let τ:=H.time ∘ E
  let run:=fun w:Key×ℝ=>w.1.1.2 + H.flow (E w.1,w.2)
  have e₀ : E v = (Flow.coefficients ((field f).about m),z 0) := by
    simp [E,d,v,Confinement.enter,Confinement.aboutCoeff,h₀]
  have ht₀ : τ v = T := by simp only [τ,Function.comp_apply,e₀,H.time_eq]
  have hb:ContDiff ℝ ω (fun g:Coeff=>Flow.coefficients (field g)):=by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [Flow.coefficients,field] <;> fun_prop
  have dD:ContDiff ℝ ω d:=((hb.comp contDiff_fst.fst).prodMk contDiff_fst.snd).prodMk contDiff_snd
  have dE : ContDiff ℝ ω E := Confinement.enter_smooth.comp dD
  have ht := H.analytic_time
  have hg := H.regular
  rw [←e₀] at hg ht
  have dg := dE.continuous.continuousAt.eventually hg
  have sub : Icc 0 (τ v) ⊆ Ioo (-H.δ) (T+H.δ) := by
    rw [ht₀]
    exact fun t h => ⟨by linarith [h.1,H.pos],by linarith [h.2,H.pos]⟩
  refine ⟨τ,run,ht₀.symm ▸ hT,ht.comp dE.contDiffAt.analyticAt,(passes he hx).1,?_,?_,?_,?_⟩
  · filter_upwards [dg] with t h
    exact congrArg (t.1.2 + ·) h.1
  · change ∀ᶠ w in 𝓝 (d v),_ at hf
    filter_upwards [dD.continuous.continuousAt.eventually hf] with w h
    have heq : H.flow (E w,τ w) = (rayReturn (field w.1.1) w.1.2 w.2,0) := by
      simpa only [d,Flow.field_coefficients,E,τ,comp_apply] using h.2
    simp [run,heq,point,launch,passage,Confinement.delta,add_assoc]
  · intro t h
    have hu : ContDiff ℝ ω (fun w:Key×ℝ=>(E w.1,w.2)):=(dE.comp contDiff_fst).prodMk contDiff_snd
    exact contDiffAt_fst.fst.snd.add
      ((hg.self_of_nhds.2 t (sub h)).1.contDiffAt.comp (v,t) (hu.of_le (by simp)).contDiffAt)
  intro t h
  filter_upwards [prod_mem_nhds dg (isOpen_Ioo.mem_nhds (sub h))] with w hw
  have hv := (hw.1.2 _ hw.2).2
  change HasDerivAt _ (((field w.1.1.1).about w.1.1.2).eval (H.flow (E w.1,w.2))) w.2 at hv
  rw [Field.eval_about,field_eval] at hv
  exact hv.const_add w.1.1.2
end Fold
end Chambers.Rock.Surge