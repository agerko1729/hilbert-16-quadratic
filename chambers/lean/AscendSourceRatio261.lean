/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import AscendThreeContact261
import AscendLine261
import AscendPositiveRatio261
import FourCycles

/-!
Three directions, source in the larger saddle chart with two
negative residues. Transfer the actual orbit, test both signs of
the transverse constant, and recover the strict smaller-chart
hypotheses from a single nonattracting orbit. The zero
constant has an invariant line and is covered by ChamberLine.lean.
-/
namespace ChamberInputs
open FourCycles FourCycles.Oblique Set
noncomputable section
variable {p : Params} {m : Plane} {G : Orbit} {P : ℝ → ℝ} {r : ℝ}

/-- The adjacent direction for a source in the larger saddle chart.
The assumption on the angular discriminant prevents a double root. -/
theorem larger_direction (hA : 0 < p.A) (hq : 0 < p.q) (hk : 0 < p.k)
    (hD : 0 < disc p) (ht : p.θ < 0) :
    ∃ d : Definite.Direction p,
      d.r = minus p ∧ d.v.B < 0 ∧ p.q < d.v.q ∧ d.v.q < 1 := by
  have hq' : p.q < 1 := sub_pos.mp hk
  have hv : p.C < 0 := by
    have hy : 0 < p.q*(1+p.q)/(p.k*(1+2*p.q)^2) := by positivity
    unfold Params.θ at ht
    linarith only [ht,hy]
  let s := Real.sqrt (disc p)
  have hs : 0 < s := Real.sqrt_pos.mpr hD
  have he : s^2 = 1+4*p.k*p.C := Real.sq_sqrt hD.le
  have hs' : s < 1 := by nlinarith only [he,hs,mul_neg_of_pos_of_neg hk hv]
  let b := minus p
  have hr : 0 < b := div_pos (sub_pos.mpr hs') (by positivity)
  have hbr : b*(2*p.k) = 1-s := div_mul_cancel₀ _ (by positivity)
  have hroot : p.k*b^2-b = p.C := by
    apply mul_left_cancel₀ (show 4*p.k ≠ 0 by positivity)
    linear_combination (2*p.k*b-1-s)*hbr + he
  have hc : b < c p b := by
    unfold c
    unfold Params.k at hbr
    linarith only [hbr,hs]
  have hdet := hr.trans hc
  have hQ : 0 < Q p b := div_pos hr hdet
  have hQ' : Q p b < 1 := (div_lt_one hdet).mpr hc
  have hb : mixed p b < 0 := by
    rw [mixed, show σ p b = 1 from ite_eq_right hdet.not_gt,one_mul]
    nlinarith only [hq',mul_lt_mul_of_pos_left hQ' hq]
  let d : Definite.Direction p := ⟨b,hA,hq,hk,hroot,hdet,hQ,hb.ne⟩
  have hB : d.v.B < 0 := hb
  refine ⟨d,rfl,hB,?_,hQ'⟩
  by_contra! hn
  have ha := mul_nonneg_of_nonpos_of_nonpos
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) (sq_nonneg p.t)) hB.le
  have hw := mul_nonneg ha (sq_nonneg (c p d.r))
  rw [← d.coeff] at hw
  exact (mul_neg_of_pos_of_neg hk ht).not_ge hw

private theorem between {a b x C : ℝ} (hc : C < 0) (hab : a < b)
    (hx : 0 < C*(x-a)*(x-b)) : x ∈ Ioo a b := by
  rw [mul_assoc] at hx
  rcases mul_neg_iff.mp (neg_of_mul_pos_right hx hc.le) with h|h
  · exact ⟨sub_pos.mp h.1,sub_neg.mp h.2⟩
  linarith only [hab,h.1,h.2]

private theorem order_roots (d : Definite.Direction p) (hB : d.v.B < 0)
    (ha : p.α < 0) (hb : p.β < 0) {s t : ℝ} (hst : s < t)
    (hfact : ∀ x, d.divpoly x = d.N*(x-d.X s)*(x-d.X t)) :
    d.X s ∈ Ioo (-1) p.A ∧ p.A < d.X t := by
  have hN : d.N < 0 := lt_of_le_of_ne (not_lt.mp (mt d.Nsign.mp hB.not_gt)) d.Nnz
  have hleft := hfact (-1)
  have hright := hfact p.A
  unfold Definite.Direction.divpoly at hleft hright
  have hp : 0 < 1+p.A := by linarith only [d.A]
  obtain ⟨hl,hu⟩ := between hN (d.X_mono hst) (show 0 < d.N*(p.A-d.X s)*(p.A-d.X t) by
    linarith only [hright,mul_neg_of_neg_of_pos ha hp])
  refine ⟨⟨?_,hl⟩,hu⟩
  by_contra! he
  have hprod := mul_nonneg_of_nonpos_of_nonpos
    (mul_nonpos_of_nonpos_of_nonneg hN.le (sub_nonneg.mpr he))
    (show -1-d.X t ≤ 0 by linarith only [hp,hu])
  linarith only [hprod,hleft,mul_neg_of_neg_of_pos hb hp]

private theorem middle_sign {v : DoubleParams} (hv : v.regular)
    (hl : 0 < v.q) (hu : v.q < 1) (ha : m.2 ∈ Ioo 1 v.K)
    (hs : 0 ≤ v.U ∧ 0 ≤ v.V) (hg : G ∈ v.field.nest m)
    (hr : ReturnAt v.field G P r) : deriv P r < 1 := by
  obtain ⟨T,hT,z,hz,hper,hzG,hno,hd⟩ := hr.multiplier
  let L : Loop v.chart.field := ⟨z,hz,⟨T/2,0,hno _ ⟨by linarith,by linarith⟩⟩,T,hT,hper⟩
  have he : range L.z = G := hzG
  obtain ⟨s,g,_,hh⟩ := v.graph_of_upper hv L (zero_lt_one.trans ha.1)
    (he.symm ▸ hg.2.2) hg.2.1
  have h := g.middle_attracts hv hl hu ha (.inl hs)
  rw [hh, DoubleParams.span_integral_eq s hno] at h
  rw [hd, ← Real.exp_zero]
  exact Real.exp_lt_exp.mpr h

private theorem same_return {F E : FourCycles.Field} (e : Conjugacy F E)
    (hr : ReturnAt F G P r) (hc : ContDiff ℝ 3 e.map) (hs : 0 < e.scale) :
    ReturnAt E (e.map '' G) P r := by
  obtain ⟨_,hu,⟨_,rfl⟩|⟨h,_⟩⟩ := e.returnAt hr hc
  · exact hu
  exact (hs.not_gt h).elim

theorem negative_residues_both (d : Definite.Direction p)
    (hB : d.v.B < 0) (hQ : d.v.q < 1) (ha : p.α < 0) (hb : p.β < 0)
    (w : d.v.BothRoots) (hy : 0 < m.2) (ht : 0 < p.field.trace m)
    (hG : G ∈ p.field.nest m) (hr : ReturnAt p.field G P r) :
    deriv P r < 1 := by
  obtain ⟨hlo,hhi⟩ := order_roots d hB ha hb w.hrs (d.divpoly_roots w.sum w.prod)
  obtain ⟨k,hk,hU,hV⟩ := d.double_values w
  obtain ⟨hrz,hsz⟩ := d.double_zero w
  have hpU := (d.positive hrz w.hr.ne').mpr hlo
  have hpV := (d.negative hsz (w.hr.trans w.hrs).ne' (hlo.1.trans (d.X_mono w.hrs))).mpr hhi
  rw [←hU] at hpU
  have h : 0 < k*w.params.V := hV.symm ▸ neg_pos.mpr hpV
  have hUV : 0 ≤ w.params.U ∧ 0 ≤ w.params.V :=
    ⟨(pos_of_mul_pos_right hpU hk.le).le,(pos_of_mul_pos_right h hk.le).le⟩
  have hm := (disk_marks p.field).subset_good (show m ∈ p.field.marks from ⟨G,hG⟩)
  have hx := direction_positive d hm hy ht
  rw [d.damping_roots w.sum w.prod] at hx
  obtain ⟨h1,h2⟩ := between hB w.hrs hx
  have hi : (w.change.map (d.change.map m)).2 ∈ Ioo 1 w.params.K := by
    rw [w.ordinate]
    exact ⟨(one_lt_div w.hr).mpr h1,div_lt_div_of_pos_right h2 w.hr⟩
  have hrt := same_return d.change hr ((matrix p d.r).linear.contDiff.add contDiff_const) zero_lt_one
  have hs : 0 < w.change.scale := inv_pos.mpr (mul_pos (neg_pos.mpr hB) w.hr)
  have hrt' := same_return w.change hrt (w.matrix.linear.contDiff.add contDiff_const) hs
  exact middle_sign (d.double_reg w hQ.ne) d.index hQ hi hUV (w.change.nest (d.change.nest hG)) hrt'

theorem negative_residues_opposite (d : Definite.Direction p)
    (hB : d.v.B < 0) (hQ : d.v.q < 1) (ha : p.α < 0) (hb : p.β < 0)
    (hy : 0 < m.2) (ht : 0 < p.field.trace m)
    (hG : G ∈ p.field.nest m) (hr : ReturnAt p.field G P r)
    (hn : 1 ≤ deriv P r) : Nonempty d.v.Roots := by
  have hm := (disk_marks p.field).subset_good (show m ∈ p.field.marks from ⟨G,hG⟩)
  let z := d.change.map m
  have hz : 0 < d.poly z.2 := direction_positive d hm hy ht
  have hd : 0 < d.v.d^2+4*d.v.B*(1+2*d.v.q)*d.v.g := by
    change 0 < d.v.d^2+4*d.v.B*d.P*d.v.g
    have hh := mul_neg_of_neg_of_pos hB hz
    unfold Definite.Direction.poly at hh
    nlinarith only [hh,sq_nonneg (2*d.v.B*z.2+d.v.d)]
  have hng : d.v.g ≠ 0 := by
    intro hg
    have ht' : 0 < d.v.field.trace z := by rw [d.trace]; exact ht
    have hr' := same_return d.change hr ((matrix p d.r).linear.contDiff.add contDiff_const)
      zero_lt_one
    have hc := d.change.nest hG
    exact hn.not_gt (ChamberLine.strong_source hg hB d.index hQ
      (d.upper hm hy) ht' hc.2.1 hc.2.2 hr')
  have hmarks : z ∈ d.v.field.marks := ⟨_,d.change.nest hG⟩
  rcases Perko.Chart.classify_roots hmarks (d.upper hm hy) hB.ne
    (mul_ne_zero d.Ppos.ne' hng) hd.ne' with hw|⟨⟨w⟩⟩
  · exact hw
  exact (hn.not_gt (negative_residues_both d hB hQ ha hb w hy ht hG hr)).elim

theorem negative_residues_small (d : Definite.Direction p)
    (hB : d.v.B < 0) (hQ : p.q < d.v.q) (hQ' : d.v.q < 1)
    (ha : p.α < 0) (hb : p.β < 0) (w : d.v.Roots) :
    Definite.Small w.params ∧ 0 < w.params.α ∧ 0 < w.params.β := by
  have hK : 0 < 1-d.v.q := sub_pos.mpr hQ'
  have ht : 0 < w.params.θ := by
    apply pos_of_mul_pos_right _ hK.le
    rw [d.opposite_θ w hQ'.ne]
    exact div_pos (mul_pos (sub_pos.mpr hQ) d.wpos)
      (mul_pos (sq_pos_of_pos d.Ppos) (sq_pos_of_neg hB))
  have hc : w.params.C < 0 := by
    change d.v.C / d.v.B^2 < 0
    apply div_neg_of_neg_of_pos _ (sq_pos_of_neg hB)
    change p.q*(p.q*d.v.q-1) < 0
    apply mul_neg_of_pos_of_neg d.q
    linarith only [d.B_eq,hB,sub_pos.mp d.k]
  refine ⟨⟨div_pos w.hr w.hs,d.index,hK,hc,ht⟩,?_⟩
  have hst := (neg_neg_of_pos w.hs).trans w.hr
  obtain ⟨hlo,hhi⟩ := order_roots d hB ha hb hst (d.opposite_poly w)
  obtain ⟨k,hk,hU,hV⟩ := d.opposite_values w
  obtain ⟨hl,hh⟩ := d.opposite_zero w
  have hpU := (d.negative hh w.hr.ne' (hlo.1.trans (d.X_mono hst))).mpr hhi
  have hpV := (d.positive hl (neg_ne_zero.mpr w.hs.ne')).mpr hlo
  exact ⟨pos_of_mul_pos_right (hU.symm ▸ neg_pos.mpr hpU) hk.le,
         pos_of_mul_pos_right (hV.symm ▸ hpV) hk.le⟩

/-- Both saddle ratios exceed two, with the full quantitative range. -/
theorem larger_source_ratios (d : Definite.Direction p)
    (hB : d.v.B < 0) (hQ : p.q < d.v.q) (hQ' : d.v.q < 1)
    (ha : p.α < 0) (hb : p.β < 0)
    (hy : 0 < m.2) (ht : 0 < p.field.trace m)
    (hG : G ∈ p.field.nest m) (hr : ReturnAt p.field G P r) (hn : 1 ≤ deriv P r) :
    ∃ w : d.v.Roots, w.params.admissible ∧ w.params.C < 0 ∧
      p.q < 1/3 ∧ d.v.q < 1/3 ∧
      (1+w.params.A)*125*w.params.k*w.params.θ/32 < w.params.β ∧
      w.params.α < w.params.A*(w.params.β-w.params.θ) := by
  obtain ⟨w⟩ := negative_residues_opposite d hB hQ' ha hb hy ht hG hr hn
  obtain ⟨hs,hu,hv⟩ := negative_residues_small d hB hQ hQ' ha hb w
  have hm := (disk_marks p.field).subset_good (show m ∈ p.field.marks from ⟨G,hG⟩)
  let a := w.change.map (d.change.map m)
  have hw := w.change.nest (d.change.nest hG)
  have hgood := (disk_marks w.params.field).subset_good
    (show a ∈ w.params.field.marks from ⟨_,hw⟩)
  have hya : 0 < a.2 := by
    rw [show a.2 = (d.change.map m).2 / w.s from w.ordinate _]
    exact div_pos (d.upper hm hy) w.hs
  have hf : w.params.field.attractingFocus a := by
    refine ⟨hgood,?_⟩
    unfold a
    rw [w.trace,d.trace]
    exact div_neg_of_pos_of_neg ht (mul_neg_of_neg_of_pos hB w.hs)
  have hr' := same_return d.change hr ((matrix p d.r).linear.contDiff.add contDiff_const)
    zero_lt_one
  have hsc : w.change.scale < 0 := inv_neg''.mpr (mul_neg_of_neg_of_pos hB w.hs)
  obtain ⟨Q,hret,hs'⟩ := w.change.returnAt hr' (w.matrix.linear.contDiff.add contDiff_const)
  have hder : deriv Q r ≤ 1 := by
    rcases hs' with ⟨h,_⟩|⟨_,h⟩
    · exact (h.not_gt hsc).elim
    nlinarith only [h,mul_le_mul_of_nonneg_right hn hret.deriv_pos.le]
  have had := smaller_sink hs hu hv.le hf hya hw.2.2 hret hder
  have hmore := smaller_residues hs hu hv.le hf hya hw.2.2 hret hder
  have hq0 : d.v.q < 1/3 := had.2.1.2.1
  exact ⟨w,had,hs.C,hQ.trans hq0,hq0,hmore⟩

theorem larger_source_both_sign (d : Definite.Direction p)
    (hB : d.v.B < 0) (hQ : p.q < d.v.q) (hQ' : d.v.q < 1)
    (ha : p.α < 0) (hb : p.β < 0)
    (hy : 0 < m.2) (ht : 0 < p.field.trace m)
    (hG : G ∈ p.field.nest m) (hr : ReturnAt p.field G P r) (h : Contact P r) :
    iteratedDeriv 3 (P-id) r < 0 := by
  obtain ⟨w,hs,hC,_⟩ := larger_source_ratios d hB hQ hQ' ha hb hy ht hG hr h.tangent.ge
  obtain ⟨Q,hQ0,he⟩ := reflected_contact d hB w hy ht hG hr h
  have hx : w.params.nonexceptional := ne_of_lt
    (lt_of_lt_of_le hC (div_nonneg hs.2.1.1.le (sq_nonneg (1-2*w.params.q))))
  have hh := single_orbit w.params hs hx Q r hQ0
  obtain ⟨_,_,_,_,_,_,hret,_⟩ := hQ0
  rw [← displacement_higher (n:=3) (by decide) hret.smooth, he, neg_pos] at hh
  exact hh

end
end ChamberInputs
