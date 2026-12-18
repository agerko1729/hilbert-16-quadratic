/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- Local copy of ChamberAffineNoLoop.lean from the manuscript archive.
   Only imports have been renamed. -/
/- Two ordinate graphs of an affine candidate, parametrized by log of the
positive velocity variable. Only the heights need derivatives, even at the
saddle. No derivative of an inverse height occurs in the proof. -/
import StrandRefAffinePair261
import Mathlib.Analysis.Calculus.FDeriv.Extend

noncomputable section
open Set Filter ChamberAffineSmall ChamberAffinePair
namespace ChamberAffineNoLoop
variable {r a b K : ℝ} {y z : ℝ → ℝ}

-- A negative minimum is impossible. On the nonnegative side the
-- integrating factor has strictly positive derivative against the gap.
private theorem exclude {f g : ℝ → ℝ} {B : ℝ}
    (hab : a < b) (hc : ContinuousOn f (Icc a b)) (ha : f a = 0) (hb : f b = 0)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t)
    (hn : ∀ t ∈ Ioo a b, f t < 0 → 0 < g t)
    (hp : ∀ t ∈ Ioo a b, 0 ≤ f t → 0 < B*f t+g t) : False := by
  obtain ⟨c,hc',hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hc
  have hc0 : 0 ≤ f c := by
    by_contra! h
    have h₁ : a < c := hc'.1.lt_of_ne (by intro e; rw [← e,ha] at h; exact lt_irrefl 0 h)
    have h₂ : c < b := hc'.2.lt_of_ne (by intro e; rw [e,hb] at h; exact lt_irrefl 0 h)
    have hi : c ∈ Ioo a b := ⟨h₁,h₂⟩
    have hl := hm.isLocalMin (Icc_mem_nhds h₁ h₂)
    exact (hn c hi h).ne' (hl.hasDerivAt_eq_zero (hd c hi))
  let u := fun t => Real.exp (B*t)*f t
  have hs : StrictMonoOn u (Icc a b) := by
    have he : Continuous (fun t : ℝ => Real.exp (B*t)) := by fun_prop
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (he.continuousOn.mul hc)
    rw [interior_Icc]
    intro t ht
    have h : 0 < B*f t+g t := hp t ht (hc0.trans (hm (Ioo_subset_Icc_self ht)))
    have hu : HasDerivAt u (Real.exp (B*t)*(B*f t+g t)) t := by
      apply ((((hasDerivAt_id' t).const_mul B).exp).fun_mul (hd t ht)).congr_deriv
      ring
    change 0 < deriv u t
    rw [hu.deriv]
    exact mul_pos (Real.exp_pos _) h
  have h := hs (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  simp only [u,ha,hb,mul_zero,lt_self_iff_false] at h

-- The tangent to the negative branch at the partner v of x is a
-- support line. Its slope lies between zero and that at saddle height.
private theorem pressure (hr : 0 < r) (hr' : r ≤ 1/100) :
    ∃ B : ℝ, ∀ x ∈ Ioc 0 1, ∀ u ∈ Ioo (-r) 0,
      (H r x < H r u → P r x < P r u) ∧
      (H r u ≤ H r x → P r x < B*(H r x-H r u)+P r u) := by
  have htop : r < 1/5 := by linarith
  obtain ⟨s,hs₀,hs₁,he⟩ := partner hr (height_pos hr)
  refine ⟨S r s,?_⟩
  intro x hx u hu
  have hi : x ∈ Icc 0 1 := ⟨hx.1.le,hx.2⟩
  have hh : 0 < H r x := by
    simpa only [show H r 0 = 0 by simp [H]] using height_inc hr (left_mem_Icc.mpr zero_le_one) hi hx.1
  obtain ⟨v,hv₀,hv₁,hv⟩ := partner hr hh
  have iv : v ∈ Ioc (-r) 0 := ⟨hv₀,hv₁.le⟩
  have is' : s ∈ Ioc (-r) 0 := ⟨hs₀,hs₁.le⟩
  have hsv : s ≤ v := by
    by_contra! hn
    have ht := height_dec hr iv is' hn
    rw [hv,he] at ht
    exact (not_lt_of_ge ((height_inc hr).monotoneOn hi (right_mem_Icc.mpr zero_le_one) hx.2)) ht
  have cmp := paired_small hr hr' hx.1 hx.2 hv₀ hv₁ hv.symm
  have hs := support hr htop hv₀ hv₁ hu.1 hu.2
  unfold intercept at hs
  rw [hv] at hs
  have hj : P r x < S r v*(H r x-H r u)+P r u := by linarith only [cmp,hs]
  constructor
  · intro h
    have hk := mul_neg_of_pos_of_neg (S_positive hr htop hv₀ (hv₁.trans zero_lt_one)) (sub_neg.mpr h)
    linarith only [hj,hk]
  intro h
  have ht := (Sneg hr htop).antitoneOn is' iv hsv
  exact hj.trans_le (add_le_add_left (mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr h)) _)

/-- The ordinate is continuous between the two section points. The
    *height* satisfies the scalar equation, including at a saddle. -/
structure Leg (r a b K : ℝ) (z : ℝ → ℝ) : Prop where
  cont : ContinuousOn z (Icc a b)
  left : H r (z a) = 0
  right : H r (z b) = 0
  ode : ∀ t ∈ Ioo a b, HasDerivAt (fun u => H r (z u)) (K-Real.exp t-P r (z t)) t

private theorem continuous_at_zero (hr : 0 < r) {v : ℝ} (h : H r v = 0) :
    ContinuousAt (H r) v := by
  have hl : 1+v/r ≠ 0 := by
    intro hh
    have he : v = -r := by field_simp at hh; linarith only [hh]
    unfold H at h
    rw [hh, Real.log_zero, he] at h
    nlinarith only [hr,h,sq_nonneg r]
  unfold H
  fun_prop

theorem Leg.height (c : Leg r a b K z) (hr : 0 < r) :
    ContinuousOn (fun t => H r (z t)) (Icc a b) := by
  intro t ht
  rcases ht.1.eq_or_lt with h | hl
  · subst t
    exact (continuous_at_zero hr c.left).comp_continuousWithinAt (c.cont a ht)
  rcases ht.2.eq_or_lt with h | hu
  · subst t
    exact (continuous_at_zero hr c.right).comp_continuousWithinAt (c.cont b ht)
  exact (c.ode t ⟨hl,hu⟩).continuousAt.continuousWithinAt

/-- At one exceptional time the ordinate may have a corner. Only
    continuity and avoidance of the pole are needed there. -/
theorem through {c : ℝ} (hr : 0 < r) (hc : c ∈ Ioo a b) (hz : -r < z c)
    (h : ContinuousOn z (Icc a b)) (ha : H r (z a) = 0) (hb : H r (z b) = 0)
    (hd : ∀ t ∈ Ioo a b, t ≠ c →
      HasDerivAt (fun u => H r (z u)) (K-Real.exp t-P r (z t)) t) :
    Leg r a b K z := by
  refine ⟨h,ha,hb,?_⟩
  intro t ht
  rcases ne_or_eq t c with hn|eq
  · exact hd t ht hn
  subst t
  let f := fun u => H r (z u)
  let g := fun u => K-Real.exp u-P r (z u)
  have ha' := h.continuousAt (Icc_mem_nhds hc.1 hc.2)
  have hf : ContinuousAt f c := (height_deriv hr hz).continuousAt.comp ha'
  have hm : z c + r ≠ 0 := by linarith
  have hg : ContinuousAt g c := by unfold g P; fun_prop
  have hl (t : ℝ) (ht : t ∈ Ioo a c) : HasDerivAt f (g t) t :=
    hd t ⟨ht.1,ht.2.trans hc.2⟩ ht.2.ne
  have hu (t : ℝ) (ht : t ∈ Ioo c b) : HasDerivAt f (g t) t :=
    hd t ⟨hc.1.trans ht.1,ht.2⟩ ht.1.ne'
  have A : HasDerivWithinAt f (g c) (Iic c) c := by
    apply hasDerivWithinAt_Iic_of_tendsto_deriv
      (fun t ht => (hl t ht).differentiableAt.differentiableWithinAt)
      hf.continuousWithinAt (Ioo_mem_nhdsLT hc.1)
    apply (hg.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [Ioo_mem_nhdsLT hc.1] with t ht
    exact (hl t ht).deriv.symm
  have B : HasDerivWithinAt f (g c) (Ici c) c := by
    apply hasDerivWithinAt_Ici_of_tendsto_deriv
      (fun t ht => (hu t ht).differentiableAt.differentiableWithinAt)
      hf.continuousWithinAt (Ioo_mem_nhdsGT hc.2)
    apply (hg.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [Ioo_mem_nhdsGT hc.2] with t ht
    exact (hu t ht).deriv.symm
  change HasDerivAt f (g c) c
  simpa using A.union B

theorem no_match (hr : 0 < r) (hr' : r ≤ 1/100) (hab : a < b)
    (up : Leg r a b K z) (down : Leg r a b K y)
    (hz : MapsTo z (Ioo a b) (Ioc 0 1))
    (hy : MapsTo y (Ioo a b) (Ioo (-r) 0)) : False := by
  obtain ⟨B,hB⟩ := pressure hr hr'
  let f := fun t => H r (z t)-H r (y t)
  let g := fun t => P r (y t)-P r (z t)
  have hd (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt f (g t) t := by
    apply ((up.ode t ht).fun_sub (down.ode t ht)).congr_deriv
    unfold g
    ring
  have ha : f a = 0 := by simp only [f,up.left,down.left,sub_self]
  have hb : f b = 0 := by simp only [f,up.right,down.right,sub_self]
  refine exclude (B := B) hab ((up.height hr).sub (down.height hr)) ha hb hd ?_ ?_
  · intro t ht h
    exact sub_pos.mpr ((hB _ (hz ht) _ (hy ht)).1 (sub_neg.mp h))
  intro t ht h
  have u := (hB _ (hz ht) _ (hy ht)).2 (sub_nonneg.mp h)
  change 0 < B*(H r (z t)-H r (y t))+(P r (y t)-P r (z t))
  linarith only [u]

end ChamberAffineNoLoop
