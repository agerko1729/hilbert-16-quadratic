/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- Local copy of ChamberEndpointVariation.lean from the manuscript archive.
   Only imports have been renamed. -/
import StrandRefTimeIntegral261

/-! Parameter variations in the physical chart, using the downward
coordinate on the vertical section at each lower turn.  The analytic
first return near the orbit is constructed.  The saddle assertion
applies to two smooth solution families with bounded parameter columns
at the two ends.  Existence of saddle manifold families is separate. -/
open FourCycles Set Filter MeasureTheory ChamberTimeIntegral
open ChamberLoopBarrier (r)
open ChamberPressure (Branch)
open scoped Topology
noncomputable section
namespace ChamberEndpointVariation

variable {p : Params} {l b a t : ℝ} {z η : ℝ → Plane} {X : Column}
  {Γ : Orbit} {c : ChamberRight.Homoclinic p} {P : ℝ → ℝ} {s₀ : ℝ}

def Vary (p : Params) (z η : ℝ → Plane) (X : Column) (t : ℝ) :=
  HasDerivAt η (Retention.jac p.field (z t) (η t)+perturb p X (z t)) t

def prim (p : Params) (z η : ℝ → Plane) (a t : ℝ) :=
  trace p z a t * det (η t) (p.field.eval (z t))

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

theorem turned {w : Plane} (hy : 0 < w.2) (hv : (p.field.eval w).2=0) :
    p.field.eval w=(p.R w.2,0) := by
  have hh := hv
  rw [p.field_eval] at hh
  have he : w.1=p.xNull w.2 := by
    rw [p.xNull_eq,eq_div_iff hy.ne']
    change w.1*w.2+p.A*p.t=0 at hh
    linarith only [hh]
  conv_lhs => rw [show w=(p.xNull w.2,w.2) by exact Prod.ext he rfl]
  exact p.field_nullcline hy.ne'

theorem orbit_derivative (u : ChamberLoopGeometry.Data Γ c)
    (hr : ReturnAt p.field Γ P s₀) (hn : deriv P s₀=1)
    (hv : ∀ t ∈ Icc u.d.a u.d.c, Vary p u.L.z η X t) :
    orbit u X=p.R u.d.lo*((η u.d.a).2-(η u.d.c).2) := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => primitive u.L.ode (hv t (by rwa [uIcc_of_le (u.d.ab.trans u.d.bc).le] at ht)) u.d.a)
    ((clock_cont u.L.ode u.d.a X).intervalIntegrable u.d.a u.d.c)
  have hh : trace p u.L.z u.d.a u.d.c=1 := by
    unfold trace
    rw [intervalIntegral.integral_symm,ChamberActualClock.period_trace u hr hn,neg_zero,Real.exp_zero]
  have hf : p.field.eval (u.L.z u.d.a)=(p.R u.d.lo,0) := turned (u.d.pos _) u.d.turn_a
  unfold orbit
  rw [he,prim,prim,hh,u.d.closed,hf]
  simp only [trace,intervalIntegral.integral_same,Real.exp_zero,one_mul,det]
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

def coef (p : Params) (z : Plane) := (1-p.A+z.2+p.q*(z.1+p.xNull z.2))/z.2

theorem horizontal (w : Plane) (hw : 0<w.2) :
    (p.field.eval w).1 = p.R w.2 + coef p w*(p.field.eval w).2 := by
  rw [p.field_eval]
  dsimp only [Params.R,coef]
  simp only [p.xNull_eq,div_eq_mul_inv,Params.t]
  generalize (1+2*p.q)⁻¹=d
  field_simp
  ring

theorem singular {f : Branch} {h : ℝ} (hb : 0 < b) (he : p.R b=0)
    (hh : f.Turn l b b h) : f.Saddle p l b b := by
  have hc : ContinuousAt p.R b := by
    unfold Params.R
    simp_rw [p.xNull_eq]
    fun_prop (disch := positivity)
  exact ⟨hh.speed,by simpa only [zero_mul] using hh.speed.mul hh.common,
    by simpa only [he,zero_mul] using hc.continuousWithinAt.tendsto.mul hh.common⟩

def Decay (p : Params) (z : ℝ → Plane) (F : Filter ℝ) : Prop :=
  Tendsto (fun t => trace p z 0 t*(p.field.eval (z t)).1) F (𝓝 0) ∧
  Tendsto (fun t => trace p z 0 t*(p.field.eval (z t)).2) F (𝓝 0)

theorem decay {f : Branch} {F : Filter ℝ} {k : ℝ} (hl : 0 < l) (hb : 0 < b)
    (hk : 0 < k) (hf : f.Saddle p l b b)
    (ht : Tendsto z F (𝓝 (p.xNull b,b)))
    (hy : ∀ᶠ t in F, (z t).2 ∈ Ioo l b)
    (he : ∀ᶠ t in F, ChamberActualClock.Equates p f z 0 t k) : Decay p z F := by
  have hY : Tendsto (fun t => (z t).2) F (𝓝 b) := (continuous_snd.tendsto _).comp ht
  have hin : Tendsto (fun t => (z t).2) F (𝓝[Ioo l b] b) :=
    tendsto_nhdsWithin_iff.mpr ⟨hY,hy⟩
  have hr := ((ChamberPressure.dr (q := p.q) hb).continuousAt.tendsto.comp hY).div_const k
  have hh : ∀ᶠ t in F, r p.q (z t).2/k*f.H (z t).2=trace p z 0 t := by
    filter_upwards [he] with t h
    rw [div_mul_eq_mul_div,h.2,mul_div_cancel_left₀ _ hk.ne']
    rfl
  have hv : Tendsto (fun t => trace p z 0 t*(p.field.eval (z t)).2) F (𝓝 0) := by
    have hh' := hr.mul (hf.velocity.comp hin)
    simp only [Function.comp_apply,mul_zero] at hh'
    apply hh'.congr'
    filter_upwards [he,hh] with t h h'
    rw [h.1,mul_comm (p.field.eval _).2,←mul_assoc,h']
  have hf' : Tendsto (fun t => trace p z 0 t*p.R (z t).2) F (𝓝 0) := by
    have hh' := hr.mul (hf.force.comp hin)
    simp only [Function.comp_apply,mul_zero] at hh'
    apply hh'.congr'
    filter_upwards [hh] with t h'
    rw [mul_comm (p.R _),←mul_assoc,h']
  have hcoef : ContinuousAt (coef p) (p.xNull b,b) := by
    unfold coef
    simp_rw [p.xNull_eq]
    fun_prop (disch := positivity)
  refine ⟨?_,hv⟩
  have h := hf'.add (hv.mul (hcoef.tendsto.comp ht))
  simp only [zero_mul,add_zero,Function.comp_apply] at h
  apply h.congr'
  filter_upwards [hy] with t h'
  rw [horizontal (z t) (hl.trans h'.1)]
  ring

theorem terminal (hp : p.saddleRange) {w : ℝ → ℝ}
    (B : ChamberBranches.Bundle p w (p.A-c.M) (p.A+c.h) b) :
    Decay p c.z atTop ∧ Decay p c.z atBot := by
  obtain ⟨k,hk,he,hf⟩ := ChamberActualClock.infinite_solo hp B
  have ht := (B.lo.trans B.sectionL).trans B.sectionU
  have stop : B.f.Saddle p (p.A-c.M) (p.A+c.h) (p.A+c.h) ∧
      B.g.Saddle p (p.A-c.M) (p.A+c.h) (p.A+c.h) := by
    rcases B.stop with ⟨a,hf,hg⟩|⟨_,hf,hg,_⟩
    · exact ⟨singular ht c.saddle hf,singular ht c.saddle hg⟩
    exact ⟨hf,hg⟩
  constructor
  · refine decay B.lo ht hk stop.1 ?_ ?_ ((eventually_gt_atTop 0).mono he)
    · simpa only [one_mul] using c.stop 1 (by norm_num)
    filter_upwards [eventually_gt_atTop 0] with t ht'
    simpa only [one_mul] using ChamberActualClock.projected c (j := 1) (by norm_num) ht'
  refine decay B.lo ht hk stop.2 ?_ ?_ ((eventually_lt_atBot 0).mono hf)
  · simpa only [Function.comp_def,neg_one_mul,neg_neg] using
      (c.stop (-1) (by norm_num)).comp tendsto_neg_atBot_atTop
  filter_upwards [eventually_lt_atBot 0] with t ht'
  simpa only [neg_one_mul,neg_neg] using
    ChamberActualClock.projected c (j := -1) (by norm_num) (neg_pos.mpr ht')

def Bounded (η : ℝ → Plane) (F : Filter ℝ) :=
  ∃ B : ℝ, ∀ᶠ t in F, |(η t).1| ≤ B ∧ |(η t).2| ≤ B

theorem Decay.ends {F : Filter ℝ} (hd : Decay p z F) (hh : Bounded η F) :
    Tendsto (prim p z η 0) F (𝓝 0) := by
  obtain ⟨B,h⟩ := hh
  have he (x y : ℝ → ℝ) (hb : ∀ᶠ t in F, |x t|≤B) (hy : Tendsto y F (𝓝 0)) :
      Tendsto (fun t => x t*y t) F (𝓝 0) := by
    have hz := hy.abs.const_mul B
    rw [abs_zero,mul_zero] at hz
    apply squeeze_zero_norm' _ hz
    filter_upwards [hb] with t ht
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)
  have h₁ := he (fun t => (η t).1) _ (h.mono (fun _ h => h.1)) hd.2
  have h₂ := he (fun t => (η t).2) _ (h.mono (fun _ h => h.2)) hd.1
  have ht := h₁.sub h₂
  rw [sub_zero] at ht
  apply ht.congr'
  exact Eventually.of_forall (fun _ => by unfold prim det; ring)

def move (p : Params) (X : Column) (t : ℝ) : Params :=
  {p with A := p.A+t*X.A, e := p.e+t*X.e, j := p.j+t*X.j}

theorem move_eval (p : Params) (X : Column) (t : ℝ) (w : Plane) :
    (move p X t).field.eval w=p.field.eval w+t • perturb p X w := by
  rw [Params.field_eval,Params.field_eval]
  ext <;> dsimp [move,perturb,Params.t] <;> ring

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
    unfold perturb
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

def inner (u : ChamberLoopGeometry.Data Γ c) (X : Column) := orbit u X/p.R u.d.lo
def outer (c : ChamberRight.Homoclinic p) (X : Column) := loop c X/p.R (p.A-c.M)

theorem inner_height (u : ChamberLoopGeometry.Data Γ c)
    (hr : ReturnAt p.field Γ P s₀) (hn : deriv P s₀=1)
    (f : Family p u.L.z X (Icc u.d.a u.d.c)) {s t : ℝ → ℝ}
    (hs : s 0=u.d.a) (ht : t 0=u.d.c) (h₁ : DifferentiableAt ℝ s 0) (h₂ : DifferentiableAt ℝ t 0) :
    HasDerivAt (fun v => f.height s v - f.height t v) (inner u X) 0 := by
  have hac := (u.d.ab.trans u.d.bc).le
  have he := f.endpoint (left_mem_Icc.mpr hac) hs h₁ u.d.turn_a
  have hf := f.endpoint (right_mem_Icc.mpr hac) ht h₂ (by rw [u.d.closed]; exact u.d.turn_a)
  unfold inner
  rw [orbit_derivative u hr hn f.variation,mul_div_cancel_left₀ _ (show p.R u.d.lo≠0 from u.d.bottom.ne')]
  exact he.sub hf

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

theorem divided {f : Column → ℝ} {a m d : ℝ} (h : Basis f a m) (hd : 0<d) :
    Basis (fun X => f X/d) a m := by
  refine ⟨div_pos h.pos hd,fun X => ?_⟩
  rw [←h.exact_row X]
  unfold ChamberTimeIntegral.slope
  dsimp only
  have hj := h.pos
  field_simp

theorem separate_height (u : ChamberLoopGeometry.Data Γ c)
    (hi : Regular (orbit u)) (ho : Regular (loop c))
    (h : Separate (orbit u) (loop c) p b) : Separate (inner u) (outer c) p b :=
  separate (divided hi u.d.bottom) (divided ho (ChamberLoopGeometry.bottom c)) h.1

theorem ascent_height (u : ChamberLoopGeometry.Data Γ c)
    (h : Ascent (orbit u) (loop c) p) : Ascent (inner u) (outer c) p := by
  obtain ⟨hi,ho,hg,⟨t,j,he,hf⟩,hL⟩ := h
  exact ⟨(divided hi u.d.bottom).regular,(divided ho (ChamberLoopGeometry.bottom c)).regular,hg,
    ⟨t,j,by rw [inner,he,zero_div],div_pos hf (ChamberLoopGeometry.bottom c)⟩,fun hh => by
      obtain ⟨t,j,he,hf,hd⟩ := hL hh
      exact ⟨t,j,by rw [inner,he,zero_div],div_pos hf (ChamberLoopGeometry.bottom c),hd⟩⟩

namespace Family
variable {S : Set ℝ} (g : Family p z X S)

structure Hit (b : ℝ) where
  time : ℝ → ℝ
  base : time 0=b
  smooth : DifferentiableAt ℝ time 0
  section_eq : ∀ᶠ s in 𝓝 0, (g.f (s,time s)).1=(z b).1
  unique_at : ∀ᶠ w in 𝓝 ((0,b):Plane), (g.f w).1=(z b).1 ↔ time w.1=w.2

theorem crosses (ht : t ∈ S) (hv : (p.field.eval (z t)).1 ≠ 0) : Nonempty (g.Hit t) := by
  let f := fun w => (g.f w).1
  have hf : ContDiffAt ℝ 1 f (0,t) := (g.smooth t ht).fst.of_le (by norm_num)
  have dz : HasDerivAt (fun s => g.f (0,s)) (p.field.eval (z t)) t := by
    simpa only [move_eval,g.same t ht,zero_smul,add_zero] using (g.ode t ht).self_of_nhds
  have hh : fderiv ℝ f (0,t) (0,1) ≠ 0 := by
    have hd := (hf.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t (0:ℝ)).prodMk (hasDerivAt_id t))
    have he : HasDerivAt (fun s => f (0,s)) (p.field.eval (z t)).1 t := dz.fst
    rwa [hd.unique he]
  have hi : ((fderiv ℝ f (0,t)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hh),?_⟩
    ext
    simp
  have he : f (0,t)=(z t).1 := congrArg Prod.fst (g.same t ht)
  refine ⟨⟨hf.implicitFunction one_ne_zero hi,hf.implicitFunction_apply_self one_ne_zero hi,
    (hf.contDiffAt_implicitFunction one_ne_zero hi).differentiableAt one_ne_zero,?_,?_⟩⟩
  · rw [←he]; exact hf.eventually_apply_implicitFunction one_ne_zero hi
  rw [←he]; exact hf.eventually_apply_eq_iff_implicitFunction one_ne_zero hi
end Family

def Section (w : Plane) (ε : ℝ) := {y : Plane | y.1=w.1 ∧ y.2≤w.2+ε}

theorem at_start {w : Plane} {ε : ℝ} (hε : 0<ε) : w ∈ Section w ε :=
  ⟨rfl,le_add_of_nonneg_right hε.le⟩

theorem avoid (hz : p.field.Solution z) (hc : z b=z a) (hv : (p.field.eval (z a)).1 ≠ 0)
    (hl : ∀ t ∈ Ioo a b, (z a).2<(z t).2) :
    ∃ ε > (0:ℝ), ∀ t ∈ Ioo a b, z t ∉ Section (z a) ε := by
  have en (s : ℝ) (he : z s=z a) :
      ∀ᶠ w : Plane in 𝓝 (0,s), w.2 ≠ s → z w.2 ∉ Section (z a) w.1 := by
    have hd : HasDerivAt (fun t => (z t).1) (p.field.eval (z s)).1 s := (hz s).fst
    rw [he] at hd
    have hn := eventually_nhdsWithin_iff.mp (hd.eventually_ne (c := (z a).1) hv)
    filter_upwards [(continuous_snd.tendsto ((0,s):Plane)).eventually hn] with w h h' h''
    exact h h' h''.1
  have hh : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ t ∈ Icc a b, t∈Ioo a b → z t ∉ Section (z a) ε := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    rcases ht.1.eq_or_lt with h|hl'
    · subst t; exact (en a rfl).mono (fun _ h h' => h h'.1.ne')
    rcases ht.2.eq_or_lt with h|hu'
    · subst t; exact (en b hc).mono (fun _ h h' => h h'.2.ne)
    have h₁ : ContinuousAt (fun w : Plane => (z a).2+w.1) (0,t) := continuousAt_const.add continuousAt_fst
    have h₂ : ContinuousAt (fun w : Plane => (z w.2).2) (0,t) := by
      have h : ContinuousAt (fun w : Plane => z w.2) (0,t) := (hz t).continuousAt.comp continuousAt_snd
      exact h.snd
    have he : (z a).2+(0:ℝ)<(z t).2 := by rw [add_zero]; exact hl t ⟨hl',hu'⟩
    filter_upwards [h₁.eventually_lt h₂ he] with w h _ h'
    exact h.not_ge h'.2
  have hj : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ ∀ t ∈ Ioo a b, z t ∉ Section (z a) ε := by
    filter_upwards [self_mem_nhdsWithin,hh.filter_mono nhdsWithin_le_nhds] with ε h h'
    exact ⟨h,fun t ht => h' t (Ioo_subset_Icc_self ht) ht⟩
  exact hj.exists

set_option maxHeartbeats 1000000 in
theorem tube {w : Plane} {ε : ℝ} (hb : 0 < b) (he : z 0=w) (hf : z b=w)
    (hz : p.field.Solution z) (hv : (p.field.eval w).1 ≠ 0) (hε : 0 < ε)
    (hs : ∀ t ∈ Ioo 0 b, z t ∉ Section w ε) :
    Nonempty (Flow.SectionFlow (Flow.coefficients p.field) z b (Section w ε)) := by
  let height := fun y : Plane => y.1-w.1
  have ha : AnalyticAt ℝ height w := by
    apply ContDiffAt.analyticAt
    unfold height
    fun_prop
  have hD : fderiv ℝ height w (p.field.eval w) ≠ 0 := by
    have hm := ((hasFDerivAt_fst (𝕜 := ℝ) (p := w)).sub_const w.1).fderiv
    unfold height; rw [hm]; exact hv
  have hc : IsClosed (Section w ε) :=
    (isClosed_eq continuous_fst continuous_const).inter (isClosed_le continuous_snd continuous_const)
  refine Flow.analytic_section (c := Flow.coefficients p.field) (z := z) (u := height) hb
    (fun t _ => hz t) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rwa [hc.closure_eq]
  · rw [he]; exact at_start hε
  · rw [hf]; exact at_start hε
  · exact fun _ h => sub_eq_zero.mpr h.1
  · rw [hf]
    filter_upwards [continuousAt_snd.eventually_lt continuousAt_const (lt_add_of_pos_right w.2 hε)] with y hy h
    exact ⟨sub_eq_zero.mp h,hy.le⟩
  · rwa [he]
  · rwa [hf]
  · rw [he]; exact hD
  rw [hf]; exact hD

theorem move_zero (p : Params) (X : Column) : move p X 0 = p := by
  cases p; simp [move]

theorem coefficients (p : Params) (X : Column) :
    ContDiff ℝ 2 (fun s => Flow.coefficients (move p X s).field) := by
  apply contDiff_pi.mpr
  intro j
  fin_cases j <;> simp [Flow.coefficients,Params.field,move] <;> fun_prop

theorem through (hz : p.field.Solution z) (ht : a < b) (hc : z b=z a)
    (hv : (p.field.eval (z a)).1 ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hs : ∀ t ∈ Ioo a b, z t ∉ Section (z a) ε) (X : Column) :
    ∃ (g : Family p z X (Icc a b)) (v : ℝ → ℝ), v 0=b ∧ DifferentiableAt ℝ v 0 ∧
      ∀ᶠ s in 𝓝 0, g.f (s,a)=z a ∧ g.f (s,v s) ∈ Section (z a) ε ∧
        (move p X s).field.FirstHit (Section (z a) ε) (z a) (g.f (s,v s)) := by
  let o := fun t => z (t+a)
  have h₀ : o 0=z a := by unfold o; rw [zero_add]
  have h₁ : o (b-a)=z a := by unfold o; rw [sub_add_cancel,hc]
  have he (t : ℝ) : HasDerivAt o (p.field.eval (o t)) t := by
    simpa only [Function.comp_def,one_smul] using (hz (t+a)).scomp t ((hasDerivAt_id' t).add_const a)
  obtain ⟨K⟩ := tube (sub_pos.mpr ht) h₀ h₁ he hv hε (fun t h => hs (t+a)
    ⟨by linarith only [h.1],by linarith only [h.2]⟩)
  let D := fun t => (Flow.coefficients (move p X t).field,z a)
  let E := fun w : Plane => (D w.1,w.2-a)
  have hd : D 0 = (Flow.coefficients p.field,o 0) := by unfold D; rw [move_zero,h₀]
  have hD : ContDiff ℝ 2 D := (coefficients p X).prodMk contDiff_const
  have hE : ContDiff ℝ 2 E := (hD.comp contDiff_fst).prodMk (contDiff_snd.sub contDiff_const)
  have near := hD.continuous.continuousAt.eventually (hd.symm ▸ K.regular)
  have hit := hD.continuous.continuousAt.eventually (hd.symm ▸ K.first)
  have inside (t : ℝ) (h : t ∈ Icc a b) : t-a ∈ Ioo (-K.δ) (b-a+K.δ) := by
    constructor <;> linarith only [h.1,h.2,K.pos]
  let g : Plane → Plane := K.flow ∘ E
  have hsame (t : ℝ) (h : t ∈ Icc a b) : g (0,t)=z t := by
    change K.flow (D 0,t-a)=_
    rw [hd,K.agrees _ ⟨sub_nonneg.mpr h.1,sub_le_sub_right h.2 a⟩]
    simp only [o,sub_add_cancel]
  have hg (t : ℝ) (h : t ∈ Icc a b) : ContDiffAt ℝ 2 g (0,t) := by
    have hf : ContDiffAt ℝ 2 K.flow (E (0,t)) := ((near.self_of_nhds.2 _ (inside t h)).1.contDiffAt)
    exact hf.comp (0,t) hE.contDiffAt
  have ho (t : ℝ) (h : t ∈ Icc a b) : ∀ᶠ w in 𝓝 ((0,t):Plane),
      HasDerivAt (fun s => g (w.1,s)) ((move p X w.1).field.eval (g w)) w.2 := by
    have hm : ∀ᶠ s in 𝓝 t, s-a ∈ Ioo (-K.δ) (b-a+K.δ) :=
      (continuousAt_id.sub continuousAt_const).eventually (isOpen_Ioo.mem_nhds (inside t h))
    filter_upwards [prod_mem_nhds near hm] with w hw
    have hv := (hw.1.2 _ hw.2).2.scomp w.2 ((hasDerivAt_id' _).sub_const a)
    simpa only [one_smul,g,E,D,Function.comp_def,Flow.field_coefficients] using hv
  let v := fun t => K.time (D t)+a
  have hd' : DifferentiableAt ℝ K.time (D 0) := by rw [hd]; exact K.analytic_time.differentiableAt
  refine ⟨⟨g,hsame,hg,ho⟩,v,by unfold v; rw [hd,K.time_eq,sub_add_cancel],
    (hd'.comp _ (hD.differentiable (by norm_num) _)).add_const _,?_⟩
  filter_upwards [near,hit] with s h h'
  change K.flow (D s,a-a)=z a ∧ _
  have him : (D s).2 ∈ Section (z a) ε := at_start hε
  have hend : g (s,v s)=K.flow (D s,K.time (D s)) := by
    change K.flow (D s,(K.time (D s)+a)-a)=_
    rw [add_sub_cancel_right]
  refine ⟨by rw [sub_self,h.1],?_⟩
  rw [hend]
  exact h' him

def Realized (u : ChamberLoopGeometry.Data Γ c) : Prop :=
  let w := u.L.z u.d.a
  ∃ ε > (0:ℝ), ∀ X : Column, ∃ e : ℝ → Plane, e 0=w ∧
    (∀ᶠ s in 𝓝 0, e s ∈ Section w ε ∧ (move p X s).field.FirstHit (Section w ε) w (e s)) ∧
    HasDerivAt (fun s => w.2 - (e s).2) (inner u X) 0

theorem realized (u : ChamberLoopGeometry.Data Γ c)
    (hr : ReturnAt p.field Γ P s₀) (hn : deriv P s₀=1) : Realized u := by
  let d := u.d
  have hc := d.ab.trans d.bc
  have hv : (p.field.eval (u.L.z d.a)).1≠0 := by
    rw [turned (d.pos _) d.turn_a]
    exact d.bottom.ne'
  have hnear (t : ℝ) (ht : t ∈ Ioo d.a d.c) : (u.L.z d.a).2 < (u.L.z t).2 := by
    rcases le_total t d.b with hh|hh
    · exact d.rising_mono (left_mem_Icc.mpr d.ab.le) ⟨ht.1.le,hh⟩ ht.1
    rw [←d.closed]
    exact d.falling_anti ⟨hh,ht.2.le⟩ (right_mem_Icc.mpr d.bc.le) ht.2
  obtain ⟨ε,hε,hs⟩ := avoid u.L.ode d.closed hv hnear
  refine ⟨ε,hε,fun X => ?_⟩
  obtain ⟨f,v,hv₀,hd,hv'⟩ := through u.L.ode hc d.closed hv hε hs X
  let e := fun s => f.f (s,v s)
  have he : e 0=u.L.z d.a := by unfold e; rw [hv₀,f.same _ (right_mem_Icc.mpr hc.le),d.closed]
  refine ⟨e,he,hv'.mono (fun _ h => h.2),?_⟩
  have hi := inner_height u hr hn f (s := fun _ => d.a) rfl hv₀ (differentiableAt_const _) hd
  apply hi.congr_of_eventuallyEq
  filter_upwards [hv'] with t h
  change (u.L.z d.a).2-(e t).2=(f.f (t,d.a)).2-(e t).2
  rw [h.1]

def Splits (c : ChamberRight.Homoclinic p) : Prop :=
  ∀ (X : Column) (f : Family p c.z X (Ici 0)) (g : Family p c.z X (Iic 0)),
    Bounded f.column atTop → Bounded g.column atBot →
    Nonempty (f.Hit 0) ∧ Nonempty (g.Hit 0) ∧ ∀ (i : f.Hit 0) (o : g.Hit 0),
    HasDerivAt (fun s => f.height i.time s - g.height o.time s) (outer c X) 0

theorem splits (hp : p.saddleRange) {w : ℝ → ℝ}
    (B : ChamberBranches.Bundle p w (p.A-c.M) (p.A+c.h) b)
    (hi : ∀ X, Integrable (clock p c.z 0 X)) : Splits c := by
  have hz : (p.field.eval (c.z 0)).1≠0 := by
    rw [c.turn,p.field_nullcline B.lo.ne']
    exact (ChamberLoopGeometry.bottom c).ne'
  intro X f g hf hg
  exact ⟨f.crosses (mem_Ici.mpr le_rfl) hz, g.crosses (mem_Iic.mpr le_rfl) hz, fun i o =>
    outer_height B.lo (hi X) (terminal hp B) f g hf hg i.base o.base i.smooth o.smooth⟩

def Contact (u : ChamberLoopGeometry.Data Γ c) : Prop :=
  Realized u ∧ Splits c ∧ Ascent (inner u) (outer c) p ∧
  (∀ v : ℝ, 0<v → p.R (-v)=0 → deriv p.R (-v)=0 → Separate (inner u) (outer c) p v)

theorem path (hp : p.indefinite) {z : Plane}
    (heq : p.field.eval z=0) (hsink : p.field.trace z<0) (hy : 0 < z.2)
    (hsur : Surrounds Γ z) (hr : ReturnAt p.field Γ P s₀) (hn : deriv P s₀=1)
    (a : ChamberHomoclinic.Path p b) :
    ∃ (c : ChamberRight.Homoclinic p) (u : ChamberLoopGeometry.Data Γ c),
      p.A+c.h=b ∧ (∃ t : ℝ, c.z=fun s => a.z (s+t)) ∧ Contact u := by
  obtain ⟨c,u,h₀,h₁,hI,h,h'⟩ := ChamberTimeIntegral.path hp heq hsink hy hsur hr hn a
  obtain ⟨ha,_⟩ := ChamberPhysicalRank.path hp heq hsink hy hsur hr hn a
  let B := ChamberBranches.positive_loop u ha hp.2.1 zero_lt_one
  refine ⟨c,u,h₀,h₁,realized u hr hn,splits u.hp B hI,ascent_height u h,?_⟩
  exact fun v hv hd he => separate_height u h.1 h.2.1 (h' v hv hd he)

end ChamberEndpointVariation
