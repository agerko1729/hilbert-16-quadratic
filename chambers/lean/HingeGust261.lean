/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/

import HingeOreDim261
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge.Ore
namespace Gust
open FourCycles

abbrev Vec:=ℝ×ℝ×ℝ×ℝ
variable (p:Vec) (a:Plane)
def T₀:=T p.1 p.2.2.2
def d:=p.2.2.1
def coeff (t:ℝ):=Ore.F (p.1-2*d p*t) (p.2.1+3*T₀ p*t) (d p) (p.2.2.2+d p*t)
def raw:=Ore.F p.1 p.2.1 (d p) p.2.2.2
def power:=first p.1 p.2.1 (d p) p.2.2.2
@[simp] theorem start:coeff p 0=raw p:=by simp [coeff,raw]
theorem linear (t:ℝ):Hopf.first (coeff p t) 0=power p+(d p^2+3*T₀ p^2)*t:=by
  rw [coeff,focal];unfold power first T₀ T;ring
def force (z:Plane):Plane:=(-2*d p*z.1*z.2-3*T₀ p*z.2^2,d p*z.2^2)
def tilted (t:ℝ):=field (coeff p t)
theorem tilted_eval (t:ℝ) (z:Plane):(tilted p t).eval z=vel (raw p) z+t • force p z:=by
  rw [tilted,field_eval]
  ext <;>simp [raw,coeff,Ore.F,force,vel,hom] <;>ring
def H (z:Plane):= -d p*z.1*z.2^2-T₀ p*z.2^3
def mark (z:Plane):=d p*z.1+T₀ p*z.2
def fee (z:Plane):=z.2^2*(mark p z)^2
def rate (z v:Plane):= -d p*z.2^2*v.1-(2*d p*z.1*z.2+3*T₀ p*z.2^2)*v.2
theorem slope {z:ℝ→Plane} {v:Plane} {t:ℝ} (h:HasDerivAt z v t):
    HasDerivAt (fun s=>H p (z s)) (rate p (z t) v) t:=by
  have hx:HasDerivAt (fun s=>(z s).1) v.1 t:=h.fst
  have hy:HasDerivAt (fun s=>(z s).2) v.2 t:=h.snd
  apply (((hx.const_mul (-d p)).fun_mul (hy.pow 2)).fun_sub ((hy.pow 3).const_mul (T₀ p))).congr_deriv
  simp [rate];ring
theorem adjusted (t:ℝ) (z:Plane):fee p z=wedge (force p z) ((tilted p t).eval z)-
    (rate p z ((tilted p t).eval z)-(tilted p t).trace z*H p z):=by
  simp [fee,mark,force,H,rate,tilted,coeff,field_eval,field_trace,vel,hom,tr,Ore.F,wedge,T₀,T];ring
def tippedGap (z : Plane) := rayReturn (tilted p z.1) a z.2 - z.2
def tippedData (z : Plane) : Flow.Data × ℝ := ((Flow.coefficients (tilted p z.1),a),z.2)

theorem tipped_coefficients : ContDiff ℝ ω (fun c => Flow.coefficients (tilted p c)) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [Flow.coefficients,tilted,field,coeff,Ore.F] <;> fun_prop

theorem tipped_smooth : ContDiff ℝ ω (tippedData p a) :=
  (((tipped_coefficients p).comp contDiff_fst).prodMk contDiff_const).prodMk contDiff_snd

variable {p a} {c x : ℝ}

theorem tipped_regular_ray (he : (tilted p c).eval a = 0)
    (h : Confinement.HasRay (tilted p c) a x) :
    AnalyticAt ℝ (tippedGap p a) (c,x) ∧
      ∀ᶠ y in 𝓝 (c,x), Confinement.HasRay (tilted p y.1) a y.2 := by
  obtain ⟨ha,hh⟩ := h.family he
  have hg : tippedGap p a = Confinement.rayDisp ∘ tippedData p a := by
    ext z
    simp [tippedGap,tippedData,Confinement.rayDisp,Confinement.delta]
  rw [hg]
  change AnalyticAt ℝ Confinement.rayDisp (tippedData p a (c,x)) at ha
  change ∀ᶠ w in 𝓝 (tippedData p a (c,x)), Confinement.HasRay (Flow.field w.1.1) w.1.2 w.2 at hh
  refine ⟨ha.comp (tipped_smooth p a).contDiffAt.analyticAt,?_⟩
  filter_upwards [(tipped_smooth p a).continuous.continuousAt.eventually hh] with y hy
  simpa [tippedData] using hy

private theorem mixed {f : Plane → Plane} {w : Plane} {ψ : ℝ → Plane} {t : ℝ} {u v : Plane}
    (hs : ContDiffAt ℝ 2 f w) (dψ : HasDerivAt ψ u t) (e : ψ t = w) :
    HasDerivAt (fun s => fderiv ℝ f (ψ s) v) (fderiv ℝ (fderiv ℝ f) w u v) t := by
  have hc : ContDiffAt ℝ 1 (fderiv ℝ f) w := hs.fderiv_right (by norm_num)
  have hd := (hc.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq t dψ e.symm
  simpa only [Function.comp_apply,map_zero,add_zero] using hd.clm_apply (hasDerivAt_const t v)

theorem column {f : Plane → Plane} {t : ℝ}
    (hc : ContDiffAt ℝ 2 f (c,t))
    (hode : ∀ᶠ w in 𝓝 (c,t),
      HasDerivAt (fun s => f (w.1,s)) ((tilted p w.1).eval (f w)) w.2) :
    let ξ := fun u => fderiv ℝ f (c,u) (1,0)
    let F := (tilted p c)
    HasDerivAt ξ (Retention.jac F (f (c,t)) (ξ t) + force p (f (c,t))) t := by
  let F := (tilted p c)
  have hs : IsSymmSndFDerivAt ℝ f (c,t) := hc.isSymmSndFDerivAt (by simp)
  have h₁ := (hasDerivAt_id c).prodMk (hasDerivAt_const c t)
  have h₂ := (hasDerivAt_const t c).prodMk (hasDerivAt_id t)
  have hm := mixed (v := (1,0)) hc h₂ rfl
  have hn := mixed (v := (0,1)) hc h₁ rfl
  have heq : ∀ᶠ u in 𝓝 c, fderiv ℝ f (u,t) (0,1) =
      F.eval (f (u,t)) + (u-c) • force p (f (u,t)) := by
    filter_upwards [h₁.continuousAt.eventually hode,
      h₁.continuousAt.eventually (hc.eventually (by simp))] with u hu hd
    have hx := (hd.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t u).prodMk (hasDerivAt_id t))
    rw [show fderiv ℝ f (u,t) (0,1) = (tilted p u).eval (f (u,t)) from hx.unique hu]
    unfold F
    rw [tilted_eval,tilted_eval]
    module
  have hd := Retention.field_rate F ((hc.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt c h₁)
  have hy := (hc.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt c h₁
  have hf : Differentiable ℝ (force p) := by unfold force;fun_prop
  have hy' := (hf (f (c,t))).hasFDerivAt.comp_hasDerivAt c hy
  have ht := hd.add (((hasDerivAt_id c).sub_const c).smul hy')
  have hr := hn.unique (ht.congr_of_eventuallyEq heq)
  simp only [Function.comp_apply,id_eq,sub_self,_root_.zero_smul,one_smul,zero_add] at hr
  rw [hs (0,1) (1,0),hr] at hm
  exact hm


end Gust
end Chambers.Hinge.Ore