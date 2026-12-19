/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import AscendDuneNonline261

noncomputable section
namespace ChamberInputs.SmallSource
open Set FourCycles FourCycles.Oblique
variable {p:Params} {m:Plane}

theorem margin (h:Definite.Small p) (hb:0<p.β)
    (hm:m∈p.field.marks) (hy:0<m.2) (hs:0<p.field.trace m) :
    p.θ*(1+p.A)<p.α+p.β := by
  have ha:p.α<0:=by
    rcases Params.sign_of_upper_mark h.range hy hm with ⟨he,_⟩|⟨he,_⟩|⟨_,ha⟩
    · exact (hs.not_gt he).elim
    · exact (hs.ne' he).elim
    exact ha
  obtain ⟨σ,ρ,hσ,hr,hh⟩ := corrected_above h.A h.q h.k (mul_neg_of_pos_of_neg h.θ ha)
    (mul_pos h.θ hb) ((Saddle.regular_nest h.range hy).matched hm)
  have h₀ := hh 0
  have h₁ := hh 1
  unfold Positive.correction at h₀ h₁
  linarith only [h₀,h₁,mul_pos h.θ (show 0 < σ+ρ-2*p.A by linarith only [hσ,hr])]

theorem below (h:Definite.Small p) (d : Definite.Direction p) (hq : 1 < d.v.q)
    (ht : 0 < d.v.B) (hb : 0<p.β)
    (hm : m ∈ p.field.marks) (hy : 0 < m.2) (hs : 0<p.field.trace m) :
    ∃ w : d.v.BothRoots, w.params.regular ∧ 0 < w.params.L ∧
      w.params.U < 0 ∧ 0 < w.params.V ∧
      0 < (w.change.map (d.change.map m)).2 ∧ (w.change.map (d.change.map m)).2 < 1 := by
  have hsum := (mul_pos h.θ (add_pos zero_lt_one h.A)).trans (margin h hb hm hy hs)
  have hg := nonline d h.C hq ht hb hsum hm hy hs
  have hn := d.Nsign.mpr ht
  have hz := d.upper ((disk_marks p.field).subset_good hm) hy
  obtain ⟨Γ,hΓ⟩ := hm
  have hΓ' := d.change.nest hΓ
  have hm' : d.change.map m ∈ d.v.field.marks := ⟨_,hΓ'⟩
  rcases Perko.Chart.classify_roots hm' hz ht.ne' (mul_ne_zero d.Ppos.ne' hg)
    (strict hm' hz ht) with ⟨⟨w⟩⟩ | ⟨⟨w⟩⟩
  · let a := w.change.map (d.change.map m)
    have ha : a ∈ w.params.field.marks := ⟨_,w.change.nest hΓ'⟩
    have hu : 0 < a.2 := by rw [w.ordinate]; exact div_pos hz w.hs
    have hp := d.opposite_reg w hq.ne'
    have htr : 0 < w.params.field.trace a := by
      rw [w.trace,d.trace]
      exact div_pos hs (mul_pos ht w.hs)
    have hα : w.params.α < 0 := by
      rcases Params.sign_of_upper_mark hp hu ha with ⟨ht',_⟩|⟨ht',_⟩|⟨_,ha⟩
      · exact (htr.not_gt ht').elim
      · exact (htr.ne' ht').elim
      exact ha
    have hst := (neg_neg_of_pos w.hs).trans w.hr
    have hlo := d.low_positive hst hn hb hsum (d.opposite_poly w)
    obtain ⟨k,hk,hi,ho⟩ := d.opposite_values w
    have hs := d.opposite_zero w
    have ht' := (d.positive hs.2 w.hr.ne').mp (by linarith only [hi,mul_neg_of_pos_of_neg hk hα])
    have hr := (d.positive hs.1 (neg_ne_zero.mpr w.hs.ne')).mpr ⟨hlo,(d.X_mono hst).trans ht'.2⟩
    have hβ := pos_of_mul_pos_right (ho.symm ▸ hr) hk.le
    exact (node_no_match hp hq (d.high_sign hq w) hα hβ.le
      ((Saddle.regular_nest hp hu).matched ha)).elim
  let v := w.params
  have hp := d.double_reg w hq.ne'
  have hL : 0 < v.L := by
    rw [d.double_L w]
    exact div_pos (mul_pos (sub_pos.mpr ((sub_pos.mp d.k).trans hq)) d.wpos)
      (mul_pos (sq_pos_of_pos d.Ppos) (sq_pos_of_pos ht))
  let a := w.change.map (d.change.map m)
  have hm : 0 < a.2 := by rw [w.ordinate]; exact div_pos hz w.hr
  have hc := w.change.nest hΓ'
  have htrace : v.field.trace a < 0 := by
    rw [w.trace,d.trace]
    exact div_neg_of_pos_of_neg hs (mul_neg_of_neg_of_pos (neg_neg_of_pos ht) w.hr)
  have he := v.trace_at_zero hp a hc.2.1
  unfold DoubleParams.A at he
  have hs : 0 < (a.2-1)*(a.2-v.K) := by linarith only [he,mul_neg_of_neg_of_pos htrace hm]
  have hlo := d.low_positive w.hrs hn hb hsum (d.divpoly_roots w.sum w.prod)
  have hz := d.double_zero w
  have hxy := d.X_mono w.hrs
  obtain ⟨k,hk,hi,ho⟩ := d.double_values w
  obtain ⟨g,_⟩ := v.graph_of_nest hp hm hc
  rcases mul_pos_iff.mp hs with H | H
  · have hK := sub_pos.mp H.2
    obtain ⟨_,hw⟩ := g.high_active hp.1 hK
    have hv := g.V_neg hp.1 (hw.bot.trans_lt hw.start).le hK
    have hpos := (d.positive hz.2 (w.hr.trans w.hrs).ne').mp (by
      linarith only [ho,mul_neg_of_pos_of_neg hk hv])
    have hx := (d.positive hz.1 w.hr.ne').mpr ⟨hlo,hxy.trans hpos.2⟩
    have hy' := pos_of_mul_pos_right (hi.symm ▸ hx) hk.le
    exact ((g.high_secondary_obstruction hp hq hK).1.not_gt hy').elim
  have hK := sub_neg.mp H.1
  obtain ⟨_,hw⟩ := g.low_active hp.1 hK
  have hv := g.U_neg hp.1 hK (hw.stop.trans_le hw.top).le
  have hr := (d.negative hz.1 w.hr.ne' hlo).mp (hi ▸ mul_neg_of_pos_of_neg hk hv)
  have he' := (d.negative hz.2 (w.hr.trans w.hrs).ne' (hlo.trans hxy)).mpr (hr.trans hxy)
  have hv' := pos_of_mul_pos_right (ho.symm ▸ neg_pos.mpr he') hk.le
  exact ⟨w,hp,hL,hv,hv',hm,hK⟩

end ChamberInputs.SmallSource