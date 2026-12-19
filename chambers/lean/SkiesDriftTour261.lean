import SkiesDriftField261

/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/

/-! The weighted identity of FourCycles.AffineVariation,
applied to the cubic Hamiltonian preserving a weak mark. -/
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace FourCycles.Retention.Horizontal
private lemma first {z : ℝ → Plane} {v : Plane} {t : ℝ} (h : HasDerivAt z v t) :
    HasDerivAt (fun s => (z s).1) v.1 t :=
  (hasFDerivAt_fst (𝕜 := ℝ) (p := z t)).comp_hasDerivAt t h

private lemma second {z : ℝ → Plane} {v : Plane} {t : ℝ} (h : HasDerivAt z v t) :
    HasDerivAt (fun s => (z s).2) v.2 t :=
  (hasFDerivAt_snd (𝕜 := ℝ) (p := z t)).comp_hasDerivAt t h

private lemma div_rate (a : Affine) {z : ℝ → Plane} {v : Plane} {t : ℝ}
    (h : HasDerivAt z v t) :
    HasDerivAt (fun s => a.eval (z s)) (a.x * v.1 + a.y * v.2) t :=
  ((((first h).const_mul a.x).add ((second h).const_mul a.y)).add_const a.c)

private theorem cut_rate (a:ℝ) {z:ℝ→Plane} {v:Plane} {t:ℝ} (h:HasDerivAt z v t):
    HasDerivAt (fun s=>cut a (z s)) (2*((z t).2-a)*v.2) t:=by
  convert! ((second h).sub_const a).pow 2 using 1;simp
private theorem affine_product (F:Field) (a:ℝ) {z:ℝ→Plane} {t:ℝ} (h:HasDerivAt z (F.eval (z t)) t):
    HasDerivAt (fun s=>cut a (z s)*F.trace (z s)) (wedge (F.eval (z t)) (direction F a (z t))) t:=by
  unfold direction;simp_rw [←divergence_eval]
  convert! (cut_rate a h).mul (div_rate (divergence F) h) using 1
  simp only [wedge];ring
/-- Data of the variational equation on a neutral periodic tour.
The terminal variation is the section motion plus a time correction
parallel to the field. -/
structure Tour (F : Field) (a : ℝ) (K : Set Plane) (c : ℝ) where
  T : ℝ
  period_pos : 0 < T
  z : ℝ → Plane
  ξ : ℝ → Plane
  w : ℝ → ℝ
  sec : Plane
  dt : ℝ
  closed : z T = z 0
  bounds : ∀ t ∈ Icc 0 T, z t ∈ K
  solution : ∀ t ∈ Icc 0 T, HasDerivAt z (F.eval (z t)) t
  column : ∀ t ∈ Icc 0 T, HasDerivAt ξ (jac F (z t) (ξ t) + direction F a (z t)) t
  integrating : ∀ t ∈ Icc 0 T, HasDerivAt w (-F.trace (z t) * w t) t
  positive : ∀ t ∈ Icc 0 T, 0 < w t
  start : w 0 = 1
  neutral : w T = 1
  initial : ξ 0 = 0
  terminal : ξ T = c • sec + dt • F.eval (z 0)
  active : ∃ t ∈ Icc 0 T, F.trace (z t) ≠ 0

variable {F : Field} {a : ℝ} {K : Set Plane} {c : ℝ}

def Tour.flux (h : Tour F a K c) (t : ℝ) := h.w t * cut a (h.z t) * F.trace (h.z t)^2
def Tour.normal (h : Tour F a K c) := wedge (F.eval (h.z 0)) h.sec

private lemma Tour.continuous_flux (h : Tour F a K c) :
    ContinuousOn h.flux (Icc 0 h.T) := by
  intro t ht
  have da := (cut_rate a (h.solution t ht)).continuousAt
  have db := (div_rate (divergence F) (h.solution t ht)).continuousAt
  simp_rw [divergence_eval] at db
  exact (((h.integrating t ht).continuousAt.mul da).mul (db.pow 2)).continuousWithinAt

/-- The return variation identity after integration by parts. -/
theorem Tour.weighted_identity (h : Tour F a K c) : h.normal * c = ∫ t in 0..h.T, h.flux t := by
  let g := fun t => h.w t * (wedge (F.eval (h.z t)) (h.ξ t) - cut a (h.z t) * F.trace (h.z t))
  have d (t : ℝ) (ht : t ∈ uIcc 0 h.T) : HasDerivAt g (h.flux t) t := by
    rw [uIcc_of_le h.period_pos.le] at ht
    have dv := variation_rate F (h.solution t ht) (h.column t ht)
    have dw := affine_product F a (h.solution t ht)
    convert! (h.integrating t ht).mul (dv.sub dw) using 1
    simp only [Tour.flux,Pi.sub_apply]
    ring
  have hi := h.continuous_flux
  rw [← uIcc_of_le h.period_pos.le] at hi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d hi.intervalIntegrable]
  simp [g,h.neutral,h.start,h.closed,h.initial,h.terminal,wedge,Tour.normal]
  ring

theorem Tour.off (h:Tour F a K c) (hF:Clear F a):∃t∈Icc 0 h.T,F.trace (h.z t)≠0 ∧ (h.z t).2≠a:=by
  by_contra! hh
  obtain ⟨t,ht,hn⟩:=h.active
  have hy:=hh t ht hn
  have hd:ContinuousAt (fun s=>F.trace (h.z s)) t:=by
    simp_rw [←divergence_eval];exact (div_rate _ (h.solution t ht)).continuousAt
  have he:(fun s=>(h.z s).2)=ᶠ[𝓝[Icc 0 h.T] t] (fun _=>a):=by
    filter_upwards [(hd.eventually_ne hn).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs hb
    exact hh s hb hs
  have hv:HasDerivWithinAt (fun s=>(h.z s).2) 0 (Icc 0 h.T) t :=
    (hasDerivAt_const t a).hasDerivWithinAt.congr_of_eventuallyEq he hy
  have hz:=(uniqueDiffOn_Icc h.period_pos t ht).eq_deriv _ (second (h.solution t ht)).hasDerivWithinAt hv
  exact hn (hF _ hy hz)
theorem Tour.sign (h:Tour F a K c) (hF:Clear F a):0<h.normal*c:=by
  rw [h.weighted_identity]
  apply intervalIntegral.integral_pos h.period_pos h.continuous_flux
  · intro t ht; exact mul_nonneg (mul_nonneg (h.positive t (Ioc_subset_Icc_self ht)).le (sq_nonneg _)) (sq_nonneg _)
  obtain ⟨t,ht,hv,hq⟩:=h.off hF
  exact ⟨t,ht,mul_pos (mul_pos (h.positive t ht) (sq_pos_of_ne_zero (sub_ne_zero.mpr hq))) (sq_pos_of_ne_zero hv)⟩
end FourCycles.Retention.Horizontal