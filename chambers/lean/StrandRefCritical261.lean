/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- Local copy of ChamberCritical.lean from the manuscript archive.
   Only imports have been renamed. -/
import FourCycles.RegularNests
import FourCycles.CommonWidths
import FourCycles.AfterCrossing

/-!
The low ordinate at a physical nonrepelling orbit, for either
sign of the leading coefficient C. The cutoff k/q forces the
exterior slope to stay below 1/4. By the matched-flight
comparison, some equal-force pair therefore fails strict
downcrossing. Its interior ordinate is below the cutoff.
The property is used for the large A estimates.
-/

namespace ChamberCritical
open Set FourCycles FourCycles.Saddle
noncomputable section
variable {p : Params}

def V (p : Params) (y : ℝ) :=
  y^p.k/p.k + (p.A-1)/p.q*y^(-p.q) + p.A/(1+p.q)*y^(-1-p.q)

theorem potential {y : ℝ} (hy : 0 < y) : V p y = -Saddle.F p y := by
  unfold V Saddle.F S K
  rw [show -p.q = p.k-1 by unfold Params.k; ring,
      show -1-p.q = p.k-2 by unfold Params.k; ring,
      Real.rpow_sub hy, Real.rpow_sub hy, Real.rpow_one, Real.rpow_two]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem residual_neg (hq : 0 < p.q) (hk : 0 < p.k)
    (hA : 0 < p.A) (ht : 0 < p.θ) (ha : 0 < p.α) (hb : 0 < p.β)
    {y : ℝ} (hy : p.k/p.q ≤ y) (hne : y ≠ p.A) : regularD p y < 0 := by
  have hpos := (div_pos hk hq).trans_le hy
  have hS := S_pos p hpos
  have hsub : p.k - p.q*y ≤ 0 := by
    linarith only [(div_le_iff₀ hq).mp hy]
  have hJ : Jd p y ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hS.le hsub) (by positivity)
  have hsd : 0 < Sd p y := div_pos (mul_pos hk hS) hpos
  have hya := sub_ne_zero.mpr hne
  have hpd : poleD p y < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hS) (by positivity)) (by positivity)
  unfold regularD
  linarith only [mul_pos ht hsd, mul_nonpos_of_nonneg_of_nonpos hb.le hJ,
    mul_neg_of_pos_of_neg ha hpd]

/-- The comparison is in the common height interval, including
the smaller terminal height. No genericity at the crossing is
imposed. -/
theorem critical_crossing (hq : 0 < p.q) (hq' : p.q < 1)
    (hA : p.k/p.q < p.A) (ht : 0 < p.θ) (ha : 0 < p.α) (hb : 0 < p.β)
    (s : Flights p) (hs : s.e.duration ≤ s.i.duration) :
    ∃ x ∈ Ioc 0 (min s.e.h s.i.h), W p (s.n x) = W p (s.l x) ∧
      Saddle.slope p (s.l x) ≤ Saddle.slope p (s.n x) ∧ s.l x < p.k/p.q := by
  have hk : 0 < p.k := sub_pos.mpr hq'
  have hA₀ := (div_pos hk hq).trans hA
  have hp := p.saddleRange_of_positive hA₀ hq hq'
  have hne : p.q ≠ -1 := by linarith only [hq]
  have hright (y : ℝ) (hy : p.A < y) : Saddle.slope p y < p.γ := by
    have hneg := residual_neg hq hk hA₀ ht ha hb (hA.trans hy).le hy.ne'
    have hpos := hA₀.trans hy
    have hS := S_pos p hpos
    have hsub := sub_pos.mpr hy
    have hd : 0 < heightD p y := by unfold heightD; positivity
    exact add_lt_of_neg_right _ (div_neg_of_neg_of_pos hneg hd)
  have hpair : ∃ x ∈ Ioc 0 (min s.e.h s.i.h), W p (s.n x) = W p (s.l x) ∧
      Saddle.slope p (s.l x) ≤ Saddle.slope p (s.n x) := by
    by_contra! bad
    have cross : Excursion.Crossings s.e s.i := by
      refine ⟨fun t ht => (s.right_slope hp hne ht).differentiableAt,
        fun t ht => (s.left_slope hp hne ht).differentiableAt,?_⟩
      intro x hx he
      have hu : x ∈ Ioc 0 s.e.h := ⟨hx.1,hx.2.trans (min_le_left _ _)⟩
      have hv : x ∈ Ioc 0 s.i.h := ⟨hx.1,hx.2.trans (min_le_right _ _)⟩
      rw [(s.right_slope hp hne hu).deriv, (s.left_slope hp hne hv).deriv]
      exact bad x hx he
    apply hs.not_gt
    apply cross.duration s.common
    intro x hx _ y hy
    have h : y ∈ Ioc 0 s.e.h := ⟨hx.1.trans hy.1,hy.2⟩
    rw [(s.right_slope hp hne h).deriv]
    exact ((hright _ (s.right y h).1).trans (p.gamma_lt_quarter hp.2.2.2)).le
  obtain ⟨x,hx,he,hd⟩ := hpair
  refine ⟨x,hx,he,hd,?_⟩
  by_contra! hlarge
  obtain ⟨hl,hlA,_⟩ := s.left x ⟨hx.1,hx.2.trans (min_le_right _ _)⟩
  obtain ⟨hn,_⟩ := s.right x ⟨hx.1,hx.2.trans (min_le_left _ _)⟩
  have hlneg := residual_neg hq hk hA₀ ht ha hb hlarge hlA.ne
  have hS := S_pos p hl
  have hlD : heightD p (s.l x) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (sub_neg.mpr hlA) (by positivity)) hS) (by positivity)
  have hu : p.γ < Saddle.slope p (s.l x) :=
    lt_add_of_pos_right _ (div_pos_of_neg_of_neg hlneg hlD)
  exact (hright _ hn).not_ge (hu.le.trans hd)

/-- A single transverse return of multiplier at most one suffices.
The upper bound is the ordinate of the actual top turn. -/
theorem critical_pair (hq : 0 < p.q) (hq' : p.q < 1)
    (hA : p.k/p.q < p.A) (ht : 0 < p.θ) (ha : 0 < p.α) (hb : 0 < p.β)
    {Γ : Orbit} (hu : Γ ⊆ upperHalfPlane) {P : ℝ → ℝ} {r : ℝ}
    (hP : ReturnAt p.field Γ P r) (hn : deriv P r ≤ 1) :
    ∃ l n : ℝ, 0 < l ∧ l < p.k/p.q ∧ p.A < n ∧ (∃ z ∈ Γ, n ≤ z.2) ∧
      V p l = V p n ∧
      p.θ*(n^p.k-l^p.k) = p.β*(n^p.k/(1+n)-l^p.k/(1+l)) +
                              p.α*(n^p.k/(n-p.A)+l^p.k/(p.A-l)) := by
  have hk : 0 < p.k := sub_pos.mpr hq'
  have hA₀ := (div_pos hk hq).trans hA
  have hp := p.saddleRange_of_positive hA₀ hq hq'
  obtain ⟨L,hL,d,he⟩ := flights_of_return hp hu hP
  let s := d.paired hp
  have hs : s.e.duration ≤ s.i.duration := by
    rw [he,←Real.exp_zero,Real.exp_le_exp,sub_nonpos] at hn
    exact hn
  obtain ⟨x,hx,hw,_,hsmall⟩ := critical_crossing hq hq' hA ht ha hb s hs
  have he' : x ∈ Ioc 0 s.e.h := ⟨hx.1,hx.2.trans (min_le_left _ _)⟩
  obtain ⟨hl,hlA,hlh⟩ := s.left x ⟨hx.1,hx.2.trans (min_le_right _ _)⟩
  obtain ⟨hAn,hnh⟩ := s.right x he'
  have hpos := hA₀.trans hAn
  have hF : Saddle.F p (s.l x) = Saddle.F p (s.n x) := by
    have h := hlh.trans hnh.symm
    rw [height_eq p (by linarith only [hq])] at h
    linarith only [h]
  refine ⟨s.l x,s.n x,hl,hsmall,hAn,?_,?_,?_⟩
  · exact ⟨L.z d.b, hL ▸ mem_range_self d.b, (right_spec p hp d.middle.2 he').2.1⟩
  · rw [potential hl,potential hpos,hF]
  · have hq₁ : 1+p.q ≠ 0 := by linarith only [hq]
    rw [force_regular p hA₀ hk.ne' hq.ne' hq₁ hp.2.2.2 hpos hAn.ne',
        force_regular p hA₀ hk.ne' hq.ne' hq₁ hp.2.2.2 hl hlA.ne,hF] at hw
    unfold J pole S at hw
    rw [show p.A - s.l x = -(s.l x - p.A) by ring, div_neg]
    linarith only [hw]

end
end ChamberCritical
