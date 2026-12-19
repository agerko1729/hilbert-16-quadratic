/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import FourCycles.WeakMatch
import FourCycles.SourceLimit
import FourCycles.StableWaves

/-!
Weak returns for smaller positive indices. The arguments in
WeakShape and SourceLimit of agerko1729/hilbert-16-quadratic
(revision 6d37592575d94f88fe62dfdfc4c5bff25506a7fd) are used
with a positive residue hypothesis independent of the sign
of the leading coefficient C.
-/

noncomputable section
namespace ChamberInputs
open Set FourCycles FourCycles.Saddle

variable {p : Params}

/-- Existence of a match puts the peak strictly beyond the
zero of the second focus coefficient when the section reaches it. -/
theorem smaller_weak_peak (hp : p.saddleRange) (hq : 0 < p.q) (hk : 0 < p.k)
    (hz : p.α = 0) (ht : 0 < p.θ) (hb' : p.θ < p.β)
    (hr : p.f p.p ≤ p.θ/p.β) (s : Flights p) :
    ∃ w : Shape p, 1 < w.c ∧ p.pStar < w.b ∧ w.b ≤ p.p ∧ p.f w.b = p.θ/p.β := by
  have hb := ht.trans hb'
  obtain ⟨w,hc,hw⟩ := Shape.exists_level hk (div_pos ht hb) ((div_lt_one hb).mpr hb')
  have hlo : w.b ≤ p.p := by
    by_contra! h
    have he : p.f w.b < p.f p.p := by
      unfold Params.f
      rw [div_lt_div_iff_of_pos_right hk]
      linarith only [mul_pos (sub_pos.mpr h)
        (show 0 < 1+p.k-w.b-p.p by linarith [w.kin,w.one])]
    rw [hw] at he
    exact hr.not_gt he
  refine ⟨w,hc,?_,hlo,hw⟩
  by_contra! hh
  have hn : 3*w.b ≤ 2*w.c := by
    unfold Params.pStar at hh
    unfold Shape.c
    linarith only [hh]
  obtain ⟨l,n,hl,hlA,hAn,he,hW⟩ := s.matched.1
  have hs : 0 < S p n-S p l := sub_pos.mpr (Real.rpow_lt_rpow hl.le (hlA.trans hAn) hk)
  have hv := force_difference p hp (by linarith) hk hl hlA hAn he
  rw [hW,sub_self,hz,zero_mul,add_zero] at hv
  have heq := (mul_eq_zero.mp hv.symm).resolve_left hs.ne'
  have hd : D p l n = p.f w.b := by
    rw [hw,eq_div_iff hb.ne']
    linarith only [heq]
  have hu : w.U l = w.U n := by
    unfold Shape.U
    linarith only [(div_eq_iff hs.ne').mp hd]
  obtain ⟨u,hu'⟩ := w.peak.pair_of_eq hl (hlA.trans hAn) hu
  have ha := w.small hp u hc hn hlo
  rw [Shape.Δ,hu',he,sub_self] at ha
  exact lt_irrefl _ ha

/-- Every nonlocal neutral in the strictly weakly repelling range
is an ordinary double minimum in outward radius. -/
theorem smaller_weak_minimum (hp : p.saddleRange) (hq : 0 < p.q) (hQ : p.q < 1/3)
    (hz : p.α = 0) (ht : 0 < p.θ) (hb : p.θ < p.β)
    (hr : p.f p.p < p.θ/p.β)
    {m : Plane} {r : ℝ} (hm : p.field.eval m = 0) (hy : 0 < m.2) (hr' : 0 < r)
    (hh : p.field.FirstHit (markRay m) (launch m r) (launch m r))
    (hn : deriv (rayReturn p.field m) r = 1) :
    0 < iteratedDeriv 2 (rayReturn p.field m) r := by
  obtain ⟨d⟩ := Saddle.ray_data p hp hm hy hr' hh
  obtain ⟨s⟩ := One.Stable.flights d hm hy
  have hk : 0 < p.k := sub_pos.mpr (by linarith only [hQ])
  obtain ⟨w,hc,hstar,hlo,hw⟩ := smaller_weak_peak hp hq hk hz ht hb hr.le s
  have hβ := ht.trans hb
  have hs : CubicWeak w := by
    refine ⟨hc,?_,lt_of_le_of_ne hlo ?_,(eq_div_iff hβ.ne').mp hw⟩
    · unfold Params.pStar at hstar
      unfold Shape.c
      linarith only [hstar]
    intro he
    rw [he] at hw
    exact hr.ne hw
  have hp' : WeakPower.Profile p := ⟨hp,⟨by linarith,hQ⟩,hβ⟩
  have hl : 0 < (Measure.lower p).y d.i.v.h := by
    have he : d.i.v.h = p.A-d.v.rows.l := d.i.height
    rw [he]
    change 0 < p.A+(-1)*(p.A-d.v.rows.l)
    linarith only [d.v.rows.low]
  apply d.curvature_pos hn
  exact Measure.strict_profile hp' hs hz d.o d.i hl (d.duration hn)
    (d.s.i.landing.trans d.s.o.landing.symm)

/-- A single switch forces strict repulsion on the weak sink side. -/
theorem smaller_weak_repels (hH : p.saddleRange) (hq : 0 < p.q) (hk : 0 < p.k)
    (ha : p.α = 0) (ht : 0 < p.θ) (hb' : p.θ < p.β)
    (hlim : p.p ≤ p.pStar ∨ p.θ/p.β < p.f p.p)
    (s : Flights p) : s.i.duration < s.e.duration := by
  have hq' : p.q ≠ -1 := by linarith
  have hb := ht.trans hb'
  obtain ⟨w,hc,hw⟩ := Shape.exists_level hk (div_pos ht hb) ((div_lt_one hb).mpr hb')
  have hw' := (eq_div_iff hb.ne').mp hw
  have key {l n : ℝ} (hl : 0 < l) (hlA : l < p.A) (hAn : p.A < n)
      (he : height p l = height p n) (hh : W p n = W p l) :
      w.B < n ∧ slope p n < slope p l := by
    have h := force_difference p hH hq' hk hl hlA hAn he
    have hs : 0 < S p n-S p l := sub_pos.mpr (Real.rpow_lt_rpow hl.le (hlA.trans hAn) hk)
    rw [hh,sub_self,ha,zero_mul,add_zero] at h
    have heq := (mul_eq_zero.mp h.symm).resolve_left hs.ne'
    have hd : D p l n = p.f w.b := by
      rw [hw,eq_div_iff hb.ne']
      linarith only [heq]
    have hU : w.U l = w.U n := by
      unfold Shape.U
      rw [←hd]
      have h₁ := div_mul_cancel₀ (J p n-J p l) hs.ne'
      change D p l n*(S p n-S p l) = _ at h₁
      linarith only [h₁]
    obtain ⟨v,hv⟩ := w.peak.pair_of_eq hl (hlA.trans hAn) hU
    refine ⟨v.right,?_⟩
    have hD : 0 < D p l n := by rw [hd,hw];exact div_pos ht hb
    have ht' := D_drop hH hk hl hlA hAn he hD (hlim.elim Or.inr (fun h => Or.inl (by rwa [hd,hw])))
    have hv' : slope p n-slope p l=p.β*test p (Jd p) l n (D p l n) := by
      unfold Saddle.slope regularD test
      rw [ha,hd,←hw']
      ring
    exact sub_neg.mp (hv' ▸ mul_neg_of_pos_of_neg hb ht')
  have u (t : ℝ) (ht : t ∈ Ioc 0 (min s.e.h s.i.h)) : t ∈ Ioc 0 s.e.h :=
    ⟨ht.1,ht.2.trans (min_le_left _ _)⟩
  have v (t : ℝ) (ht : t ∈ Ioc 0 (min s.e.h s.i.h)) : t ∈ Ioc 0 s.i.h :=
    ⟨ht.1,ht.2.trans (min_le_right _ _)⟩
  have hc : Excursion.Crossings s.e s.i := by
    refine ⟨fun t ht => (s.right_slope hH hq' ht).differentiableAt,
      fun t ht => (s.left_slope hH hq' ht).differentiableAt,?_⟩
    intro x hx he
    rw [(s.right_slope hH hq' (u x hx)).deriv,
      (s.left_slope hH hq' (v x hx)).deriv]
    obtain ⟨hl,hlA,h₁⟩ := s.left x (v x hx)
    obtain ⟨hAn,h₂⟩ := s.right x (u x hx)
    exact (key hl hlA hAn (h₁.trans h₂.symm) he).2
  apply hc.duration s.common
  intro x hx he y hy
  obtain ⟨hl,hlA,h₁⟩ := s.left x (v x ⟨hx.1,hx.2.le⟩)
  obtain ⟨hAn,h₂⟩ := s.right x (u x ⟨hx.1,hx.2.le⟩)
  have hy' : y ∈ Ioc 0 s.e.h := ⟨hx.1.trans hy.1,hy.2⟩
  obtain ⟨hAy,h₃⟩ := s.right y hy'
  have hm := (key hl hlA hAn (h₁.trans h₂.symm) he).1
  have hg : s.n x < s.n y := ((height_mono p hH).lt_iff_lt hAn.le hAy.le).mp
    (by rw [h₂,h₃];exact hy.1)
  rw [(s.right_slope hH hq' hy').deriv]
  have hh : regularD p (s.n y) < 0 := by
    rw [SinkRange.regularD_eq w hw' (hH.1.trans hAy),ha,zero_mul,add_zero]
    exact mul_neg_of_pos_of_neg hb (w.peak.falls _ (hm.trans hg))
  exact (add_lt_of_neg_right _ (div_neg_of_neg_of_pos hh (heightD_right p (hH.1.trans hAy) hAy))).le.trans
    (p.gamma_lt_quarter hH.2.2.2).le

end ChamberInputs
end
