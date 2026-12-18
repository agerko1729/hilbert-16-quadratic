/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import AscendClockRoot261
/-! Adaptation of ReturnVariation to a joint tube. -/
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Joint
open FourCycles
structure Maps where
  z : ℝ × Point → Plane
  time : Point → ℝ
  sec : Point → Plane

namespace Maps

def run (m : Maps) (u : Point) (t : ℝ) := m.z (t,u)
def column (m : Maps) (u v : Point) (t : ℝ) := fderiv ℝ m.z (t,u) (0,v)
def tangent (m : Maps) (u : Point) := fderiv ℝ m.sec u rad
def normal (m : Maps) (p : Params) (u : Point) :=
  -wedge ((fit p u.2).field.eval (m.sec u)) (m.tangent u)
def weight (m : Maps) (p : Params) (u : Point) (t : ℝ) :=
  Real.exp (-(∫ s in 0..t, (fit p u.2).field.trace (m.run u s)))

end Maps

/-- Regular positively oriented chart of a return through the upper half-plane. -/
structure Regular (m : Maps) (p : Params) (D : Point → ℝ) (u : Point) : Prop where
  period_pos : 0 < m.time u
  chart : ContDiffAt ℝ 2 m.sec u
  dtime : ContDiffAt ℝ 1 m.time u
  ddisp : ContDiffAt ℝ 2 D u
  start : ∀ᶠ y in 𝓝 u, m.z (0,y) = m.sec y
  returns : ∀ᶠ y in 𝓝 u, m.z (m.time y,y) = m.sec (y + D y • rad)
  orientation : 0 < m.normal p u
  upper : ∀ t ∈ Icc 0 (m.time u), 0 < (m.run u t).2
  smooth : ∀ t ∈ Icc 0 (m.time u), ContDiffAt ℝ 2 m.z (t,u)
  ode : ∀ t ∈ Icc 0 (m.time u), ∀ᶠ w in 𝓝 (t,u),
    HasDerivAt (fun s => m.z (s,w.2)) ((fit p w.2.2).field.eval (m.z w)) w.1

namespace Regular

variable {m : Maps} {p : Params} {D : Point → ℝ} {u : Point} (h : Regular m p D u)

private def line (u : Point) (v : Point) (t : ℝ) : Point := u + t • v

private lemma lineD (v : Point) : HasDerivAt (line u v) v 0 := by
  simpa only [id_eq,one_smul] using! ((hasDerivAt_id (0:ℝ)).smul_const v).const_add u

@[simp] private lemma line_zero (v : Point) : line u v 0 = u := by simp [line]

private lemma line_lim (v : Point) : Tendsto (line u v) (𝓝 0) (𝓝 u) := by
  simpa using (lineD (u := u) v).continuousAt.tendsto

variable {t : ℝ}

include h in
theorem solution (ht : t ∈ Icc 0 (m.time u)) : HasDerivAt (m.run u) ((fit p u.2).field.eval ((m.run u) t)) t := by
  exact (h.ode t ht).self_of_nhds

private lemma mixed {w : ℝ × Point} {ψ : ℝ → ℝ × Point} {c : ℝ} {u v : ℝ × Point}
    (hs : ContDiffAt ℝ 2 m.z w) (dψ : HasDerivAt ψ u c) (e : ψ c = w) :
    HasDerivAt (fun t => fderiv ℝ m.z (ψ t) v) (fderiv ℝ (fderiv ℝ m.z) w u v) c := by
  have hc : ContDiffAt ℝ 1 (fderiv ℝ m.z) w := hs.fderiv_right (by norm_num)
  have hd := (hc.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq c dψ e.symm
  simpa only [Function.comp_apply,map_zero,add_zero] using hd.clm_apply (hasDerivAt_const c v)

include h in
private lemma time_partial (ht : t ∈ Icc 0 (m.time u)) :
    ∀ᶠ w in 𝓝 (t,u), fderiv ℝ m.z w (1,0) = (fit p w.2.2).field.eval (m.z w) := by
  filter_upwards [(h.smooth t ht).eventually (by simp),h.ode t ht] with w hw he
  have hv := (hw.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt w.1
    ((hasDerivAt_id w.1).prodMk (hasDerivAt_const w.1 w.2))
  exact hv.unique he

include h in
private lemma line_arc (ht : t ∈ Icc 0 (m.time u)) (v : Point) :
    HasDerivAt (fun s => m.z (t,line u v s)) (m.column u v t) 0 :=
  ((h.smooth t ht).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const 0 t).prodMk (lineD v)) (by simp)

def vector (p : Params) (v : Point) (z : Plane) :=
  (-v.2.1*z.1+v.2.2.1*z.2+v.2.2.2,v.2.1/(1+2*p.q))

private lemma increment (v : Point) (s : ℝ) (z : Plane) :
    (fit p (line u v s).2).field.eval z = (fit p u.2).field.eval z + s • vector p v z := by
  ext <;> simp [Params.field_eval,fit,line,vector,div_eq_mul_inv] <;> ring

include h in
theorem columnD (ht : t ∈ Icc 0 (m.time u)) (v : Point) :
    HasDerivAt (m.column u v) (Retention.jac (fit p u.2).field (m.run u t) (m.column u v t) +
      vector p v (m.run u t)) t := by
  let S := fderiv ℝ (fderiv ℝ m.z) (t,u)
  have hc := h.smooth t ht
  have hs : IsSymmSndFDerivAt ℝ m.z (t,u) := hc.isSymmSndFDerivAt (by simp)
  have hm : HasDerivAt (m.column u v) (S (1,0) (0,v)) t :=
    mixed hc ((hasDerivAt_id t).prodMk (hasDerivAt_const t u)) rfl
  have hp := (hasDerivAt_const (0:ℝ) t).prodMk (lineD (u := u) v)
  have hn := mixed (v := (1,0)) hc hp (by simp)
  have hd := h.line_arc ht v
  have dy : DifferentiableAt ℝ (vector p v) (m.z (t,line u v 0)) := by
    unfold vector
    fun_prop
  have eq : ∀ᶠ s in 𝓝 (0:ℝ), fderiv ℝ m.z (t,line u v s) (1,0) =
      (fit p u.2).field.eval (m.z (t,line u v s)) + s • vector p v (m.z (t,line u v s)) := by
    have lim : Tendsto (fun s => (t,line u v s)) (𝓝 0) (𝓝 (t,u)) := by
      simpa using hp.continuousAt.tendsto
    filter_upwards [lim.eventually (h.time_partial ht)] with s he
    exact he.trans (increment v s _)
  have hy := dy.hasFDerivAt.comp_hasDerivAt 0 hd
  have hh := (Retention.field_rate (fit p u.2).field hd).add ((hasDerivAt_id 0).smul hy)
  have he := hn.unique (hh.congr_of_eventuallyEq eq)
  simp only [Function.comp_apply,id_eq,zero_smul,one_smul,zero_add,line_zero] at he
  rw [show S (1,0) (0,v) = S (0,v) (1,0) from hs _ _] at hm
  exact he ▸ hm

include h

theorem eventually : ∀ᶠ v in 𝓝 u, Regular m p D v := by
  have sc := h.chart.continuousAt
  have st : ContinuousAt m.tangent u :=
    ((h.chart.fderiv_right (m := 1) (by norm_num)).continuousAt).clm_apply continuousAt_const
  have hc : ContinuousAt (m.normal p) u := by
    unfold Maps.normal wedge
    simp only [Params.field_eval,fit]
    fun_prop
  let P := fun (v : Point) (t : ℝ) => 0 < (m.run v t).2 ∧ ContDiffAt ℝ 2 m.z (t,v) ∧
    ∀ᶠ w in 𝓝 (t,v), HasDerivAt (fun s => m.z (s,w.2)) ((fit p w.2.2).field.eval (m.z w)) w.1
  have hv : ∀ᶠ v in 𝓝 u, ∀ t ∈ Icc (0:ℝ) 1, P v (t * m.time v) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hf : ContinuousAt (fun w : Point × ℝ => (w.2 * m.time w.1,w.1)) (u,t) :=
      (continuousAt_snd.mul (h.dtime.continuousAt.comp_of_eq continuousAt_fst rfl)).prodMk
        continuousAt_fst
    have hy : t * m.time u ∈ Icc 0 (m.time u) :=
      ⟨mul_nonneg ht.1 h.period_pos.le,by simpa using mul_le_mul_of_nonneg_right ht.2 h.period_pos.le⟩
    have hu := (h.smooth _ hy).continuousAt.snd.eventually (lt_mem_nhds (h.upper _ hy))
    exact hf.eventually (hu.and (((h.smooth _ hy).eventually (by simp)).and
      (eventually_eventually_nhds.mpr (h.ode _ hy))))
  filter_upwards [h.dtime.continuousAt.eventually (lt_mem_nhds h.period_pos),
    h.chart.eventually (by simp),h.dtime.eventually (by simp),h.ddisp.eventually (by simp),
    eventually_eventually_nhds.mpr h.start,eventually_eventually_nhds.mpr h.returns,
    hc.eventually (lt_mem_nhds h.orientation),hv] with v ht h₁ h₂ h₃ h₄ h₅ h₆ h₇
  have hh (t : ℝ) (hz : t ∈ Icc 0 (m.time v)) : P v t := by
    convert! h₇ (t / m.time v) ⟨div_nonneg hz.1 ht.le,(div_le_one ht).mpr hz.2⟩ using 1
    exact (div_mul_cancel₀ t ht.ne').symm
  exact ⟨ht,h₁,h₂,h₃,h₄,h₅,h₆,fun t hx => (hh t hx).1,fun t hx => (hh t hx).2.1,
    fun t hx => (hh t hx).2.2⟩


include h

private lemma mem_start : (0:ℝ) ∈ Icc 0 (m.time u) := ⟨le_rfl,h.period_pos.le⟩
private lemma mem_end : m.time u ∈ Icc 0 (m.time u) := ⟨h.period_pos.le,le_rfl⟩

theorem closed (hz : D u = 0) : m.run u (m.time u) = m.run u 0 := by
  have he := h.returns.self_of_nhds
  rw [hz,zero_smul,add_zero] at he
  exact he.trans h.start.self_of_nhds.symm

theorem initial (v : Point) :
    m.column u v 0 = fderiv ℝ m.sec u v := by
  have hs := (h.chart.differentiableAt (by norm_num)).hasFDerivAt
  have hd := hs.comp_hasDerivAt_of_eq 0 (lineD (u := u) v) (by simp)
  exact (h.line_arc h.mem_start v).unique
    (hd.congr_of_eventuallyEq ((line_lim v).eventually h.start))

theorem terminal (hz : D u = 0) (v : Point) :
    m.column u v (m.time u) = m.column u v 0 + (fderiv ℝ D u v) • m.tangent u +
      (-(fderiv ℝ m.time u v)) • (fit p u.2).field.eval (m.run u 0) := by
  have dp := lineD (u := u) v
  have dd := (h.ddisp.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 dp (by simp)
  have dt := (h.dtime.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 dp (by simp)
  have ds := (h.chart.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (dp.add (dd.smul_const rad)) (by simp [hz])
  have dz := ((h.smooth _ h.mem_end).differentiableAt (by norm_num)).hasFDerivAt
  have dr := dz.comp_hasDerivAt_of_eq 0 (dt.prodMk dp) (by simp)
  have he := dr.unique (ds.congr_of_eventuallyEq ((line_lim v).eventually h.returns))
  have h₁ : fderiv ℝ m.z (m.time u,u) (1,0) = (fit p u.2).field.eval (m.run u 0) := by
    have hf := (h.time_partial h.mem_end).self_of_nhds
    exact hf.trans (congrArg _ (h.closed hz))
  have ev (w : ℝ) : (w,v) = (0,v) + w • ((1,0) : ℝ × Point) := by simp
  rw [ev,map_add,map_smul,h₁,map_add,map_smul] at he
  rwa [h.initial,neg_smul,←sub_eq_add_neg,eq_sub_iff_add_eq]

private lemma flux_cont (ht : t ∈ Icc 0 (m.time u)) :
    ∀ᶠ s in 𝓝 t, ContinuousAt (fun a => (fit p u.2).field.trace (m.run u a)) s := by
  have hf : Continuous (fit p u.2).field.trace := by unfold Field.trace Poly.dx Poly.dy; fun_prop
  have hv : ContinuousAt (fun a => (a,u)) t := continuousAt_id.prodMk continuousAt_const
  filter_upwards [hv.eventually ((h.smooth t ht).eventually (by simp))] with s hs
  have hh : ContinuousAt (fun a => (a,u)) s := continuousAt_id.prodMk continuousAt_const
  exact hf.continuousAt.comp (hs.continuousAt.comp_of_eq hh rfl)

theorem weightD (ht : t ∈ Icc 0 (m.time u)) :
    HasDerivAt (m.weight p u) (-(fit p u.2).field.trace (m.run u t) * m.weight p u t) t := by
  have hc := h.flux_cont ht
  obtain ⟨l,r,ht',hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp hc
  have hn := ContinuousAt.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo (fun s hs => hu hs) t ht'
  have hb : ContinuousOn (fun a => (fit p u.2).field.trace (m.run u a)) (uIcc 0 t) := by
    rw [uIcc_of_le ht.1]
    exact fun _ hs => (h.flux_cont ⟨hs.1,hs.2.trans ht.2⟩).self_of_nhds.continuousWithinAt
  have ha := (intervalIntegral.integral_hasDerivAt_right hb.intervalIntegrable hn hc.self_of_nhds).neg.exp
  rw [mul_comm]
  exact ha

omit h in
lemma weight_zero : m.weight p u 0 = 1 := by simp [Maps.weight]

end Regular
end Chambers.Ascend.Joint