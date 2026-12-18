/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- Local copy of ChamberHigh.lean from the manuscript archive.
   Only imports have been renamed. -/
import StrandRefWide261
import AscendPositiveRatio261
import FourCycles.RegularBand

/-!
This file removes the exceptional-parameter proviso from
`ChamberInputs.indefinite_sink` for a single physical orbit. In the
high-index range, detuning C excludes strictly attracting orbits.
A neutral root would then minimize the return slope on the local
surface of roots. This contradicts the ordered variation proved
in `ChamberWide`. The analytic continuation of the focus below
adapts `FourCycles.RegularBand` from agerko1729/hilbert-16-quadratic
at 6d37592575d94f88fe62dfdfc4c5bff25506a7fd.
-/

namespace ChamberHigh
open Set Filter FourCycles Restoration
open scoped Topology ContDiff
noncomputable section
private abbrev E := ℝ × (ℝ × ℝ)
variable {D : Family} {x : ℝ}

private lemma pairD {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r u : ℝ} {v : F} {f : ℝ → ℝ} {g : ℝ → F}
    (hf : HasDerivAt f u r) (hg : HasDerivAt g v r) :
    HasDerivAt (fun y => (f y, g y)) (u,v) r := by
  simpa using (hf.hasFDerivAt.prodMk hg.hasFDerivAt).hasDerivAt

private theorem slice_deriv {r : ℝ} {p : Plane} (h : DifferentiableAt ℝ D (r,p)) :
    deriv (slice D p) r = fderiv ℝ D (r,p) (1,0,0) :=
  (h.hasFDerivAt.comp_hasDerivAt r (pairD (hasDerivAt_id r) (hasDerivAt_const r p))).deriv

private abbrev Hesse (D : Family) (x : ℝ) := fderiv ℝ (fderiv ℝ D) (x,0)

private lemma mixed (hf : ContDiffAt ℝ 3 D (x,0)) {ψ : ℝ → E} {c : ℝ} {w : E}
    (dψ : HasDerivAt ψ w c) (eψ : ψ c = (x,0)) (v : E) :
    HasDerivAt (fun t => fderiv ℝ D (ψ t) v) (Hesse D x w v) c := by
  have hc : ContDiffAt ℝ 2 (fderiv ℝ D) (x,0) := hf.fderiv_right (by norm_num)
  have hd := (hc.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq c dψ eψ.symm
  simpa only [Function.comp_apply, map_zero, add_zero] using hd.clm_apply (hasDerivAt_const c v)

/-- If all nearby root slopes are nonnegative, then the neutral one
minimizes the slope on the root surface. -/
private theorem tangent (hf : ContDiffAt ℝ 3 D (x,0)) (hz : D (x,0) = 0)
    (hd : deriv (slice D 0) x = 0) (hb : 0 < Db D x)
    (hs : ∀ᶠ u : E in 𝓝 (x,0), D u = 0 → 0 ≤ deriv (slice D u.2) u.1)
    (v : E) (hv : fderiv ℝ D (x,0) v = 0) :
    Hesse D x v (1,0,0) = 0 := by
  let e : E := (0,0,1)
  let Φ := fun u : Plane => u.1 • v + u.2 • e + ((x,0) : E)
  have hΦ : ContDiff ℝ 3 Φ := by unfold Φ; fun_prop
  have h₀ : Φ (0,0) = (x,0) := by simp [Φ]
  let f := D ∘ Φ
  have hdiff := hf.differentiableAt (by norm_num)
  have hc : ContDiffAt ℝ 1 f (0,0) :=
    ((h₀.symm ▸ hf).comp (0,0) (hΦ.contDiffAt)).of_le (by norm_num)
  have hh : fderiv ℝ f (0,0) (0,1) ≠ 0 := by
    have ht := (hc.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0
      (pairD (hasDerivAt_const 0 (0:ℝ)) (hasDerivAt_id' 0))
    have hu : HasDerivAt (fun t => Φ (0,t)) e 0 := by
      simpa [Φ] using ((hasDerivAt_id' (0:ℝ)).smul_const e).add_const ((x,0):E)
    have he := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hu h₀.symm
    exact (ht.unique he).trans_ne hb.ne'
  obtain ⟨g,hg,hcg,hev,_⟩ := graph hc hh
  let ψ := fun u => Φ (u,g u)
  have hψ : ψ 0 = (x,0) := by simp only [ψ,hg,h₀]
  have ha : HasDerivAt ψ (v + deriv g 0 • e) 0 := by
    simpa only [ψ,Φ,one_smul] using
      (((hasDerivAt_id' (0:ℝ)).smul_const v).fun_add
        ((hcg.differentiableAt one_ne_zero).hasDerivAt.smul_const e)).add_const ((x,0) : E)
  have hret : ∀ᶠ t in 𝓝 0, D (ψ t) = 0 := by
    simpa only [f,ψ,Function.comp_apply,h₀,hz] using hev
  have he := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 ha hψ.symm
  have hdg : deriv g 0 = 0 := by
    have hh' := he.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq hret)
    rw [map_add,hv,zero_add,map_smul,smul_eq_mul,mul_eq_zero] at hh'
    exact hh'.resolve_right hb.ne'
  rw [hdg,zero_smul,add_zero] at ha
  have hmin : IsLocalMin (fun t => fderiv ℝ D (ψ t) (1,0,0)) 0 := by
    have hp : Tendsto ψ (𝓝 0) (𝓝 (x,0)) := by rw [← hψ];exact ha.continuousAt.tendsto
    filter_upwards [hret,hp.eventually hs,hp.eventually (hf.eventually (by simp))] with t ht hst hc'
    rw [hψ,←slice_deriv hdiff,hd]
    have hx := hst ht
    rw [slice_deriv (r := (ψ t).1) (p := (ψ t).2) (hc'.differentiableAt (by norm_num))] at hx
    exact hx
  exact hmin.hasDerivAt_eq_zero (mixed hf ha hψ (1,0,0))

private theorem slope_pos (hf : ContDiffAt ℝ 3 D (x,0)) (hz : D (x,0) = 0)
    (hs : ∀ᶠ u : E in 𝓝 (x,0), D u = 0 → 0 ≤ deriv (slice D u.2) u.1)
    (hv : deriv (slice D 0) x = 0 → 0 < Db D x ∧
      (iteratedDeriv 2 (slice D 0) x = 0 → deriv (ratio D) x < 0)) :
    0 < deriv (slice D 0) x := by
  rcases (hs.self_of_nhds hz).eq_or_lt with he|hh
  · have hd : deriv (slice D 0) x = 0 := he.symm
    obtain ⟨hb,hr⟩ := hv hd
    have ht := tangent hf hz hd hb hs
    have h₁ := ht (1,0,0) ((slice_deriv (hf.differentiableAt (by norm_num))).symm.trans hd)
    have hx := pairD (hasDerivAt_id x) (hasDerivAt_const x (0:Plane))
    have hu : iteratedDeriv 2 (slice D 0) x = 0 := by
      have heq : deriv (slice D 0) =ᶠ[𝓝 x] (fun t => fderiv ℝ D (t,0) (1,0,0)) := by
        filter_upwards [hx.continuousAt.eventually (hf.eventually (by simp))] with t ht'
        exact slice_deriv (ht'.differentiableAt (by norm_num))
      rw [show 2 = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one,heq.deriv_eq]
      exact (mixed hf hx rfl (1,0,0)).deriv.trans h₁
    let v : E := (0,1,0) - ratio D x • (0,0,1)
    have ht' : Hesse D x v (1,0,0) = 0 := ht v (by
      rw [show v = (0,1,0) - ratio D x • (0,0,1) from rfl,map_sub,map_smul,smul_eq_mul]
      exact sub_eq_zero.mpr (div_mul_cancel₀ (Da D x) hb.ne').symm)
    have hm : IsSymmSndFDerivAt ℝ D (x,0) := hf.isSymmSndFDerivAt (by simp;norm_num)
    rw [show Hesse D x v (1,0,0) = Hesse D x (1,0,0) v from hm _ _,
      show v = (0,1,0) - ratio D x • (0,0,1) from rfl,map_sub,map_smul,smul_eq_mul] at ht'
    have da : HasDerivAt (Da D) (Hesse D x (1,0,0) (0,1,0)) x := mixed hf hx rfl _
    have db : HasDerivAt (Db D) (Hesse D x (1,0,0) (0,0,1)) x := mixed hf hx rfl _
    have hz' : deriv (ratio D) x = 0 := by
      change deriv (Da D / Db D) x = 0
      rw [(da.div db hb.ne').deriv]
      unfold ratio at ht'
      field_simp at ht'
      apply div_eq_zero_iff.mpr
      left
      linarith only [ht']
    exact ((hr hu).ne hz').elim
  exact hh

open Confinement

private theorem regular_aux {p : Params} (hp : p.indefinite) (hq : 1/3 ≤ p.q)
    (hne : p.nonexceptional) {m : Plane} (hm : p.field.attractingFocus m) (hy : 0 < m.2)
    (hr : HasRay p.field m x) (hz : delta p.field m x = 0) :
    0 ≤ deriv (delta p.field m) x := by
  apply le_of_not_gt
  intro hd
  rw [delta_eq hr hm.1.1,sub_neg] at hd
  obtain ⟨Γ,hi,hP⟩ := hr.orbit hm.1.1 (sub_eq_zero.mp hz)
  have hmem := (show launch m x ∈ Γ ∩ markRay m from hi.symm ▸ mem_singleton _).1
  have hinside := periodic_inside hP.periodic hm.1 (horiz p) hmem
  have hcyc := hyperbolic_cycle (show p.field.hyperbolic Γ from ⟨_,_,hP,hd.ne⟩)
  have h := ChamberInputs.indefinite_sink hp (fun _ _ _ => hne) hm hy
    ⟨hcyc,hm.1.1,hinside⟩ hP hd.le
  exact hq.not_gt h.1.2.1.2.1

private theorem partial₁ {f : Plane → ℝ} {u : Plane} (h : DifferentiableAt ℝ f u) :
    deriv (fun y => f (u.1,y)) u.2 = fderiv ℝ f u (0,1) :=
  (h.hasFDerivAt.comp_hasDerivAt u.2 (pairD (hasDerivAt_const _ _) (hasDerivAt_id _))).deriv

/-- A strictly attracting periodic orbit survives a detuning of C that fixes the mark. -/
theorem regular_sign {p : Params} (hp : p.indefinite) (hq : 1/3 ≤ p.q)
    {m : Plane} (hm : p.field.attractingFocus m) (hy : 0 < m.2)
    (hr : HasRay p.field m x) (hz : delta p.field m x = 0) :
    0 ≤ deriv (delta p.field m) x := by
  by_cases hn : p.nonexceptional
  · exact regular_aux hp hq hn hm hy hr hz
  have hcrit := not_ne_iff.mp hn
  let u (t : ℝ) : Params := {p with C := p.C+t, j := p.j-t*m.2^2}
  have hu : u 0 = p := by simp [u]
  have he (t : ℝ) : (u t).field.eval m = 0 := by
    rw [←hm.1.1,Params.field_eval,Params.field_eval]
    refine Prod.ext ?_ rfl
    simp only [u]
    ring
  let k (t : ℝ) : Flow.Data := (Flow.coefficients (u t).field,m)
  let φ (w : Plane) := (k w.1,w.2)
  have hk : ContDiff ℝ 1 k := by
    apply ContDiff.prodMk _ contDiff_const
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [Flow.coefficients,Params.field,u] <;> fun_prop
  have hφ : ContDiff ℝ 1 φ := (hk.comp contDiff_fst).prodMk contDiff_snd
  have h₀ : φ (0,x) = ((Flow.coefficients p.field,m),x) := by simp only [φ,k,hu]
  obtain ⟨hf,hhit⟩ := hr.family hm.1.1
  rw [←h₀] at hf hhit
  let f := rayDisp ∘ φ
  have cf : ContDiffAt ℝ 1 f (0,x) := hf.contDiffAt.comp _ hφ.contDiffAt
  have ef (t y : ℝ) : f (t,y) = delta (u t).field m y := rfl
  apply le_of_not_gt
  intro hneg
  have hd : fderiv ℝ f (0,x) (0,1) < 0 := by
    rw [← partial₁ (cf.differentiableAt one_ne_zero)]
    simpa only [ef,hu] using hneg
  obtain ⟨g,hg,hcg,hzero,_⟩ := graph cf hd.ne
  have ch : ContinuousAt (fun w => fderiv ℝ f w (0,1)) (0,x) :=
    (cf.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have ht : Tendsto (fun t => (t,g t)) (𝓝 0) (𝓝 (0,x)) := by
    rw [←hg]
    exact (continuousAt_id.prodMk hcg.continuousAt).tendsto
  have hm' : ∀ᶠ t in 𝓝 0, (u t).field.attractingFocus m := by
    have hh := sink_near hm hy
    rw [show (Flow.coefficients p.field,m) = k 0 by simp [k,hu]] at hh
    filter_upwards [hk.continuous.continuousAt.eventually hh] with t ht'
    exact (ht' (he t)).1
  have hc' : ∀ᶠ t : ℝ in 𝓝 0, 0 < t → False := by
    filter_upwards [hzero,hm',ht.eventually (hφ.continuous.continuousAt.eventually hhit),
      ht.eventually (cf.eventually (by simp)),ht.eventually (ch.eventually_lt continuousAt_const hd)]
      with t ht₀ hm₁ hr' hc hd' hpos
    have hi : (u t).indefinite := ⟨hp.1,add_pos hp.2.1 hpos,hp.2.2⟩
    have hn' : (u t).nonexceptional := by
      change p.C+t ≠ p.q/(1-2*p.q)^2
      rw [←hcrit]
      linarith
    rw [ef,ef,hu,hz] at ht₀
    have hd₀ := regular_aux hi hq hn' hm₁ hy hr' ht₀
    rw [←partial₁ (hc.differentiableAt one_ne_zero)] at hd'
    exact hd₀.not_gt hd'
  obtain ⟨t,ht',hh⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (hc'.filter_mono nhdsWithin_le_nhds)).exists
  exact hh ht'
/-- Analytic continuation in the two deformation parameters of Lemma 5.12. -/
private theorem analytic_mark {p : Params} (hp : 0 < p.q) {b : Plane}
    (hy : 0 < b.2) (hs : b ∈ p.field.good) :
    ∃ a : Plane → Plane, a 0 = b ∧ AnalyticAt ℝ a 0 ∧
      ∀ᶠ u in 𝓝 0, (p.vary u).field.eval (a u) = 0 := by
  have he := Params.nullcline_of_mark hy hs.1
  have hR : p.R b.2 = 0 := by
    have h := hs.1
    rw [he,p.field_nullcline hy.ne'] at h
    exact congrArg Prod.fst h
  have hq : 1+2*p.q ≠ 0 := by linarith [hp]
  let f (w : Plane × ℝ) := (p.vary w.1).R w.2
  have hx : ContDiffAt ℝ ω (fun w : Plane × ℝ => (p.vary w.1).xNull w.2) (0,b.2) := by
    unfold Params.xNull Params.vary
    fun_prop (disch := exact mul_ne_zero hq hy.ne')
  have hc : ContDiffAt ℝ ω f (0,b.2) := by
    unfold f Params.R
    simp only [Params.vary] at hx ⊢
    fun_prop
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hz : fderiv ℝ f (0,b.2) (0,1) ≠ 0 := by
    have hh := (hc.differentiableAt hn).hasFDerivAt.comp_hasDerivAt b.2
      ((hasDerivAt_const b.2 (0:Plane)).prodMk (hasDerivAt_id b.2))
    have heq : fderiv ℝ f (0,b.2) (0,1) = slope p b.2 := by
      have ht : HasDerivAt p.R (fderiv ℝ f (0,b.2) (0,1)) b.2 := by
        simpa [Function.comp_def,f] using hh
      exact ht.unique (slope_deriv p hy.ne')
    rw [heq]
    have hd := good_det hs
    rw [he,det_eq p hy.ne'] at hd
    exact right_ne_zero_of_mul hd.ne'
  have hi : (fderiv ℝ f (0,b.2) ∘L .inr ℝ Plane ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hz),?_⟩
    ext
    simp
  let Y := hc.implicitFunction hn hi
  have h₀ : Y 0 = b.2 := hc.implicitFunction_apply_self hn hi
  have haY : AnalyticAt ℝ Y 0 := (hc.contDiffAt_implicitFunction hn hi).analyticAt
  let a (u : Plane) := ((p.vary u).xNull (Y u),Y u)
  have ha₀ : a 0 = b := by simp only [a,Params.vary_zero,h₀]; exact he.symm
  have ha : AnalyticAt ℝ a 0 := by
    rw [← h₀] at hx
    exact (hx.analyticAt.comp (f := fun u => (u,Y u)) (x := 0)
      (analyticAt_id.prod haY)).prod haY
  refine ⟨a,ha₀,ha,?_⟩
  filter_upwards [hc.eventually_apply_implicitFunction hn hi,
    haY.continuousAt.eventually_ne (h₀.trans_ne hy.ne')] with u hh hy'
  have heq : (p.vary u).R (Y u) = 0 := by
    change (p.vary u).R (Y u) = (p.vary 0).R b.2 at hh
    simpa [hR] using hh
  change (p.vary u).field.eval ((p.vary u).xNull (Y u),Y u) = 0
  rw [Params.field_nullcline _ hy',heq]
  rfl

private theorem analytic_sink {p : Params} (hp : 0 < p.q) {b : Plane}
    (hy : 0 < b.2) (hs : p.field.attractingFocus b) :
    ∃ a : Plane → Plane, a 0 = b ∧ AnalyticAt ℝ a 0 ∧
      ∀ᶠ u in 𝓝 0, (p.vary u).field.attractingFocus (a u) ∧ 0 < (a u).2 := by
  obtain ⟨a,ha₀,ha,he⟩ := analytic_mark hp hy hs.1
  have ht : Tendsto (fun u => (Flow.coefficients (p.vary u).field,a u)) (𝓝 0)
      (𝓝 (Flow.coefficients p.field,b)) := by
    simpa [ha₀] using ((analytic_vary p).continuous.continuousAt.prodMk ha.continuousAt).tendsto
  refine ⟨a,ha₀,ha,?_⟩
  filter_upwards [ht.eventually (sink_near hs hy),he] with u hu he
  exact hu he

/-- Variation excludes a neutral upper return in the high-index range. -/
theorem high_sign {p : Params} (hp : p.indefinite) (hq : 1/3 ≤ p.q) (hq' : p.q < 1/2)
    (hA : 2 < p.A) (hα : 0 < p.α) (hβ : p.θ < p.β)
    {m : Plane} (hm : p.field.attractingFocus m) (hy : 0 < m.2)
    (hr : HasRay p.field m x) (hz : delta p.field m x = 0) :
    0 < deriv (delta p.field m) x := by
  have ha : ChamberWide.admissible p := Oblique.high_range hp hq hq' hA hα hβ
  obtain ⟨a,ha₀,haa,hmark⟩ := analytic_sink hp.2.2.1 hy hm
  let D := Variation.ray p a
  let φ := fun u : E => ((Flow.coefficients (p.vary u.2).field,a u.2),u.1)
  have hφ : ContDiffAt ℝ 3 φ (x,0) := by
    have hf : ContDiffAt ℝ 3 (fun u : Plane => Flow.coefficients (p.vary u).field) 0 :=
      (analytic_vary p).contDiffAt.analyticAt.contDiffAt
    exact ((hf.prodMk haa.contDiffAt).comp (x,0) contDiffAt_snd).prodMk contDiffAt_fst
  have h₀ : φ (x,0) = ((Flow.coefficients p.field,m),x) := by simp [φ,ha₀]
  obtain ⟨hc,he⟩ := hr.family hm.1.1
  rw [←h₀] at hc he
  have hf : ContDiffAt ℝ 3 D (x,0) := hc.contDiffAt.comp (x,0) hφ
  have hs : slice D 0 = delta p.field m := by
    ext t
    simp only [Restoration.slice,D,Variation.ray,Params.vary_zero,ha₀]
  have hd : slice D 0 x = 0 := by rw [hs,hz]
  have hpos : ∀ᶠ u : Plane in 𝓝 0, 0 < (p.vary u).A := by
    have hv : ContinuousAt (fun u : Plane => (p.vary u).A) 0 := by
      unfold Params.vary
      fun_prop
    exact continuousAt_const.eventually_lt hv (by simpa using hp.1)
  have hn : ∀ᶠ u : E in 𝓝 (x,0), D u = 0 → 0 ≤ deriv (slice D u.2) u.1 := by
    have ht : Tendsto (fun u : E => u.2) (𝓝 (x,0)) (𝓝 0) := continuous_snd.tendsto _
    filter_upwards [ht.eventually hmark,ht.eventually hpos,hφ.continuousAt.eventually he]
      with u hm' ha' he' hz'
    have hi : (p.vary u.2).indefinite := ⟨ha',hp.2⟩
    exact regular_sign hi hq hm'.1 hm'.2 he' hz'
  rw [←hs]
  apply slope_pos hf hd hn
  intro hder
  rw [←ha₀] at hm hy hr
  exact ChamberWide.ray_derivatives ha haa hy hm hr hd hder

open Saddle

/-- One physical nonrepelling cycle at an upper attracting focus of an
indefinite horizontal chart, with no parameter exclusions. -/
theorem indefinite_sink {p : Params} (hp : p.indefinite)
    {m : Plane} (hm : p.field.attractingFocus m) (hy : 0 < m.2)
    {Γ : Orbit} {P : ℝ → ℝ} {r : ℝ} (hΓ : Γ ∈ p.field.nest m)
    (hP : ReturnAt p.field Γ P r) (hn : deriv P r ≤ 1) :
    p.admissible ∧ (1+p.A)*125*p.k*p.θ/32 < p.β := by
  apply ChamberInputs.indefinite_sink hp _ hm hy hΓ hP hn
  intro hq hq' hA
  exfalso
  have hreg := p.saddleRange_of_positive hp.1 hp.2.2.1 hp.2.2.2
  have ha : 0 < p.α := by
    rcases Params.sign_of_upper_mark hreg hy ⟨Γ,hΓ⟩ with ⟨_,ha⟩|⟨he,_⟩|⟨he,_⟩
    · exact ha
    · exact (hm.2.ne he).elim
    exact (hm.2.not_gt he).elim
  have hupp := upper_orbit hP.periodic hΓ.2.2 hm.1.1 hy
  obtain ⟨L,_,d,he⟩ := flights_of_return hreg hupp hP
  let s := d.paired hreg
  have hs : s.e.duration ≤ s.i.duration := by
    rw [he,←Real.exp_zero,Real.exp_le_exp,sub_nonpos] at hn
    exact hn
  have hb : p.θ < p.β := lt_of_not_ge fun h => hs.not_gt (s.duration_order hp ha h)
  obtain ⟨u,_,hu,hmu⟩ := launches hP.periodic hΓ.2.2
  let x := u true
  have hr := disk_return hP.periodic hΓ.2.2 hm.1.1 (horiz p) hu (hmu true) x ⟨hu,le_rfl⟩
  have hf := periodic_fixed hP.periodic hΓ.2.2 hm.1.1 (horiz p) hu (hmu true)
  obtain ⟨Λ,hΛ,hr'⟩ := hr.orbit hm.1.1 hf
  have hx : launch m x ∈ Λ ∩ markRay m := hΛ.symm ▸ mem_singleton _
  have heq := hr'.periodic.eq_of_mem hP.periodic hx.1 (hmu true)
  subst Λ
  have hd := high_sign hp hq hq' hA ha hb hm hy hr (sub_eq_zero.mpr hf)
  rw [delta_eq hr hm.1.1,hr'.deriv_eq hP,sub_pos] at hd
  exact hn.not_gt hd

end
end ChamberHigh
