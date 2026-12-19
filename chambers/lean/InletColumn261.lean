/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import InletDemand261
import InletNormal261
/-! Variation of the return displacement along a line of
    coefficients with a moving launch point. -/
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Inlet.Hit
open FourCycles (launch rayReturn wedge Field Poly)
open Wheel (peg)
variable {l g:Coeff} {b x:ℝ}

abbrev Base:=Coeff×ℝ
def pack (p:Base):FourCycles.Flow.Data×ℝ:=((FourCycles.Flow.coefficients (field p.1),0),p.2)
def D (p:Base):=rayReturn (field p.1) 0 p.2-p.2
def Ready (p:Base):=FourCycles.Confinement.HasRay (field p.1) 0 p.2
theorem smooth:ContDiff ℝ ω pack:=by
  have hc:ContDiff ℝ ω (fun f:Coeff=>FourCycles.Flow.coefficients (field f)):=by
    apply contDiff_pi.mpr
    intro i;fin_cases i <;>simp [FourCycles.Flow.coefficients,field] <;>fun_prop
  exact ((hc.comp contDiff_fst).prodMk contDiff_const).prodMk contDiff_snd
theorem regular {p:Base} (h:Ready p) (he:vel p.1 0=0):AnalyticAt ℝ D p ∧ ∀ᶠ q in 𝓝 p,Ready q:=by
  obtain ⟨ha,hh⟩:=FourCycles.Confinement.HasRay.family h ((field_eval _ _).trans he)
  have hg:D=FourCycles.Confinement.rayDisp ∘ pack:=by
    ext z;simp [D,pack,FourCycles.Confinement.rayDisp,FourCycles.Confinement.delta]
  rw [hg]
  refine ⟨ha.comp (f:=pack) smooth.contDiffAt.analyticAt,?_⟩
  filter_upwards [(smooth.continuous.tendsto p).eventually hh] with y hy
  simpa [pack,Ready] using hy

private theorem mixed {f : Plane → Plane} {w : Plane} {ψ : ℝ → Plane} {t : ℝ} {u v : Plane}
    (hs : ContDiffAt ℝ 2 f w) (dψ : HasDerivAt ψ u t) (e : ψ t = w) :
    HasDerivAt (fun s => fderiv ℝ f (ψ s) v) (fderiv ℝ (fderiv ℝ f) w u v) t := by
  have hc : ContDiffAt ℝ 1 (fderiv ℝ f) w := hs.fderiv_right (by norm_num)
  have hd := (hc.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq t dψ e.symm
  simpa only [Function.comp_apply,map_zero,add_zero] using hd.clm_apply (hasDerivAt_const t v)

theorem column {f : Plane → Plane} {t : ℝ}
    (hc : ContDiffAt ℝ 2 f ((0:ℝ),t))
    (hode : ∀ᶠ w in 𝓝 ((0:ℝ),t),
      HasDerivAt (fun s => f (w.1,s)) ((field (l+w.1 • g)).eval (f w)) w.2) :
    let ξ := fun u => fderiv ℝ f ((0:ℝ),u) (1,0)
    let F := field l
    HasDerivAt ξ (FourCycles.Retention.jac F (f ((0:ℝ),t)) (ξ t) + (field g).eval (f ((0:ℝ),t))) t := by
  let F := field l
  have hs : IsSymmSndFDerivAt ℝ f ((0:ℝ),t) := hc.isSymmSndFDerivAt (by simp)
  have h₁ := (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) t)
  have h₂ := (hasDerivAt_const t (0:ℝ)).prodMk (hasDerivAt_id t)
  have hm := mixed (v := (1,0)) hc h₂ rfl
  have hn := mixed (v := (0,1)) hc h₁ rfl
  have heq : ∀ᶠ u in 𝓝 (0:ℝ), fderiv ℝ f (u,t) (0,1) =
      F.eval (f (u,t)) + (u-(0:ℝ)) • ((field g).eval (f (u,t))) := by
    filter_upwards [h₁.continuousAt.eventually hode,
      h₁.continuousAt.eventually (hc.eventually (by simp))] with u hu hd
    have hx := (hd.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t u).prodMk (hasDerivAt_id t))
    rw [show fderiv ℝ f (u,t) (0,1) = (field (l+u • g)).eval (f (u,t)) from hx.unique hu]
    unfold F
    rw [field_eval,field_eval,field_eval,sub_zero];exact Wheel.mix_vel _ _ _ _
  have hd := FourCycles.Retention.field_rate F ((hc.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt (0:ℝ) h₁)
  have hy := FourCycles.Retention.field_rate (field g) ((hc.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt (0:ℝ) h₁)
  have ht := hd.add (((hasDerivAt_id (0:ℝ)).sub_const (0:ℝ)).smul hy)
  have hr := hn.unique (ht.congr_of_eventuallyEq heq)
  simp only [Function.comp_apply,id_eq,sub_self,zero_smul,one_smul,zero_add] at hr
  rw [hs (0,1) (1,0),hr] at hm
  exact hm

end Chambers.Sct.Inlet.Hit
