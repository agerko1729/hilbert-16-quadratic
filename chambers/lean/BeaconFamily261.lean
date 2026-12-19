/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import BeaconTime261

/-! Variation of a physical orbit or saddle arc along horizontal quadratic perturbations. -/
open FourCycles Set Filter MeasureTheory
open ChamberLoopBarrier (r)
open ChamberPressure (Branch)
open scoped Topology
noncomputable section
namespace BeaconForce
open ChamberTimeIntegral (trace trace_deriv det)
open ChamberEndpointVariation (prim turned Decay Bounded terminal)

variable {p : Params} {l b a t : ℝ} {z η : ℝ → Plane} {X : Column}
  {Γ : Orbit} {c : ChamberRight.Homoclinic p} {P : ℝ → ℝ} {s₀ : ℝ}

def Vary (p : Params) (z η : ℝ → Plane) (X : Column) (t : ℝ) :=
  HasDerivAt η (Retention.jac p.field (z t) (η t)+perturb p X (z t)) t

theorem primitive (hz : p.field.Solution z) (hv : Vary p z η X t) (a : ℝ) :
    HasDerivAt (prim p z η a) (clock p z a X t) t := by
  unfold Vary at hv
  have hf := Retention.field_rate p.field (hz t)
  have hv₁ : HasDerivAt (fun t => (η t).1) (Retention.jac p.field (z t) (η t)+perturb p X (z t)).1 t := hv.fst
  have hv₂ : HasDerivAt (fun t => (η t).2) (Retention.jac p.field (z t) (η t)+perturb p X (z t)).2 t := hv.snd
  have hf₁ : HasDerivAt (fun s => (p.field.eval (z s)).1) (Retention.jac p.field (z t) (p.field.eval (z t))).1 t := hf.fst
  have hf₂ : HasDerivAt (fun s => (p.field.eval (z s)).2) (Retention.jac p.field (z t) (p.field.eval (z t))).2 t := hf.snd
  refine ((trace_deriv hz a t).mul ((hv₁.mul hf₂).sub (hv₂.mul hf₁))).congr_deriv ?_
  dsimp [clock,det,Retention.jac,Field.trace]
  ring

theorem loop_derivative {η₁ η₂ : ℝ → Plane} (hl : 0 < p.A-c.M)
    (hi : Integrable (clock p c.z 0 X))
    (hv : ∀ t ∈ Ici 0, Vary p c.z η₁ X t) (hu : ∀ t ∈ Iic 0, Vary p c.z η₂ X t)
    (h₁ : Tendsto (prim p c.z η₁ 0) atTop (𝓝 0))
    (h₂ : Tendsto (prim p c.z η₂ 0) atBot (𝓝 0)) :
    loop c X=p.R (p.A-c.M)*((η₁ 0).2-(η₂ 0).2) := by
  have hs := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t ht => primitive c.ode (hv t ht) 0) hi.integrableOn h₁
  have hu' := integral_Iic_of_hasDerivAt_of_tendsto'
    (fun t ht => primitive c.ode (hu t ht) 0) hi.integrableOn h₂
  have he := integral_add_compl (measurableSet_Iic (a := (0:ℝ))) hi
  rw [compl_Iic,hu',hs] at he
  unfold loop
  rw [←he,prim,prim,c.turn,p.field_nullcline hl.ne']
  simp only [trace,intervalIntegral.integral_same,Real.exp_zero,one_mul,det]
  ring

def move (p : Params) (X : Column) (t : ℝ) : Params :=
  {p with C := p.C+t*X.C, e := p.e+t*X.e, j := p.j+t*X.j}

theorem move_eval (p : Params) (X : Column) (t : ℝ) (w : Plane) :
    (move p X t).field.eval w=p.field.eval w+t • perturb p X w := by
  rw [Params.field_eval,Params.field_eval]
  ext <;> dsimp [move,perturb,word,Params.t] <;> ring

structure Family (p : Params) (z : ℝ → Plane) (X : Column) (S : Set ℝ) where
  f : Plane → Plane
  same : ∀ t ∈ S, f (0,t)=z t
  smooth : ∀ t ∈ S, ContDiffAt ℝ 2 f (0,t)
  ode : ∀ t ∈ S, ∀ᶠ w in 𝓝 ((0,t):Plane),
    HasDerivAt (fun s => f (w.1,s)) ((move p X w.1).field.eval (f w)) w.2

namespace Family
variable {S : Set ℝ} (g : Family p z X S)

def column (t : ℝ) := fderiv ℝ g.f (0,t) (1,0)

/- The mixed-partial argument adapts FourCycles/RotationVariation.lean
to arbitrary affine chart directions. -/
private theorem mixed {f : Plane → Plane} {w : Plane} {ψ : ℝ → Plane} {t : ℝ} {u v : Plane}
    (hs : ContDiffAt ℝ 2 f w) (dψ : HasDerivAt ψ u t) (e : ψ t = w) :
    HasDerivAt (fun s => fderiv ℝ f (ψ s) v) (fderiv ℝ (fderiv ℝ f) w u v) t := by
  have hc : ContDiffAt ℝ 1 (fderiv ℝ f) w := hs.fderiv_right (by norm_num)
  have hd := (hc.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq t dψ e.symm
  simpa only [Function.comp_apply,map_zero,add_zero] using hd.clm_apply (hasDerivAt_const t v)

theorem variation (t : ℝ) (ht : t ∈ S) : Vary p z g.column X t := by
  have hc := g.smooth t ht
  have hs : IsSymmSndFDerivAt ℝ g.f (0,t) := hc.isSymmSndFDerivAt (by simp)
  have h₁ := (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) t)
  have h₂ := (hasDerivAt_const t (0:ℝ)).prodMk (hasDerivAt_id t)
  have hm := mixed (v := (1,0)) hc h₂ rfl
  have hn := mixed (v := (0,1)) hc h₁ rfl
  have heq : ∀ᶠ u in 𝓝 (0:ℝ), fderiv ℝ g.f (u,t) (0,1) =
      p.field.eval (g.f (u,t)) + u • perturb p X (g.f (u,t)) := by
    filter_upwards [h₁.continuousAt.eventually (g.ode t ht),
      h₁.continuousAt.eventually (hc.eventually (by simp))] with u hu hd
    have hx := (hd.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t u).prodMk (hasDerivAt_id t))
    rw [show fderiv ℝ g.f (u,t) (0,1)=(move p X u).field.eval (g.f (u,t)) from hx.unique hu,
      move_eval]
  have hf := (hc.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt (0:ℝ) h₁
  have hd := Retention.field_rate p.field hf
  have hi : DifferentiableAt ℝ (fun u => g.f (u,t)) 0 := hf.differentiableAt
  have hj : DifferentiableAt ℝ (fun u => perturb p X (g.f (u,t))) 0 := by
    unfold perturb word
    fun_prop
  have hv := hd.add ((hasDerivAt_id (0:ℝ)).smul hj.hasDerivAt)
  have hr := hn.unique (hv.congr_of_eventuallyEq heq)
  simp only [Function.comp_apply,id_eq,zero_smul,one_smul,zero_add,g.same t ht] at hr
  rw [hs (0,1) (1,0),hr] at hm
  exact hm

def height (s : ℝ → ℝ) (u : ℝ) := (g.f (u,s u)).2

theorem endpoint {s : ℝ → ℝ} (ht : t ∈ S) (hs : s 0=t) (hd : DifferentiableAt ℝ s 0)
    (hz : (p.field.eval (z t)).2=0) : HasDerivAt (g.height s) (g.column t).2 0 := by
  have h := ((g.smooth t ht).differentiableAt (by norm_num)).hasFDerivAt
  have hv := h.comp_hasDerivAt t ((hasDerivAt_const t (0:ℝ)).prodMk (hasDerivAt_id t))
  have he : fderiv ℝ g.f (0,t) (0,1)=p.field.eval (z t) := by
    have hh := hv.unique (g.ode t ht).self_of_nhds
    simpa only [move_eval,zero_smul,add_zero,g.same t ht] using hh
  have hk := h.comp_hasDerivAt_of_eq (0:ℝ) ((hasDerivAt_id (0:ℝ)).prodMk hd.hasDerivAt)
    (show ((0,t):Plane)=(0,s 0) by rw [hs])
  rw [show (1,deriv s 0) = ((1,0):Plane) + deriv s 0 • ((0,1):Plane) by simp,
    map_add,map_smul,he] at hk
  have hh : HasDerivAt (g.height s) ((g.column t).2 + deriv s 0 * (p.field.eval (z t)).2) 0 := hk.snd
  rwa [hz,mul_zero,add_zero] at hh

end Family

def outer (c : ChamberRight.Homoclinic p) (X : Column) := loop c X/p.R (p.A-c.M)
theorem outer_height (hl : 0 < p.A-c.M)
    (hi : Integrable (clock p c.z 0 X)) (he : Decay p c.z atTop ∧ Decay p c.z atBot)
    (f : Family p c.z X (Ici 0)) (g : Family p c.z X (Iic 0))
    (hf : Bounded f.column atTop) (hg : Bounded g.column atBot) {s t : ℝ → ℝ}
    (hs : s 0=0) (ht : t 0=0) (h₁ : DifferentiableAt ℝ s 0) (h₂ : DifferentiableAt ℝ t 0) :
    HasDerivAt (fun v => f.height s v - g.height t v) (outer c X) 0 := by
  have hz : (p.field.eval (c.z 0)).2=0 := by rw [c.turn,p.field_nullcline hl.ne']
  have hh := f.endpoint (mem_Ici.mpr le_rfl) hs h₁ hz
  have hk := g.endpoint (mem_Iic.mpr le_rfl) ht h₂ hz
  unfold outer
  rw [loop_derivative hl hi f.variation g.variation (he.1.ends hf) (he.2.ends hg),
    mul_div_cancel_left₀ _ (ChamberLoopGeometry.bottom c).ne']
  exact hh.sub hk

theorem move_zero (p : Params) (X : Column) : move p X 0 = p := by
  cases p; simp [move]

theorem coefficients (p : Params) (X : Column) :
    ContDiff ℝ 2 (fun s => Flow.coefficients (move p X s).field) := by
  apply contDiff_pi.mpr
  intro j
  fin_cases j <;> simp [Flow.coefficients,Params.field,move] <;> fun_prop

end BeaconForce