/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import AscendContacts261
import PositiveTests261

/-!
A single physical return suffices in the one-direction source chart.
The first three comparisons adapt the proofs in SharpShift.lean,
SourceStrip.lean and RightInterval.lean of agerko1729/hilbert-16-quadratic
at revision 6d37592575d94f88fe62dfdfc4c5bff25506a7fd. We apply each
duration inequality to the orbit itself.
-/

namespace ChamberInputs

open Set FourCycles FourCycles.Saddle FourCycles.One
noncomputable section
variable {p : Params} {b : Positive.Profile}

private theorem bounds {w E ρ S δ M : ℝ} (hw : 0 < w) (hρ : 0 < ρ) (hS : 0 < S)
    (hδ : 0 < δ) (hM : w ≤ M) (hv : w^2 ≤ E) (he : 0 ≤ E+(S-ρ)*w-ρ*S)
    (hh : E ≤ δ*(S-ρ)*w) : ρ < (1+δ)*M ∧ 1/S < δ/ρ := by
  have hl : ρ*w ≤ E := by
    rcases le_total w ρ with hr|hr
    · linarith only [he,mul_le_mul_of_nonneg_right hr hS.le]
    linarith only [hv,mul_le_mul_of_nonneg_right hr hw.le]
  have hu : E < δ*S*w := by linarith only [hh,mul_pos (mul_pos hδ hρ) hw]
  have h₁ : ρ < (1+δ)*w := by
    apply lt_of_mul_lt_mul_right _ hS.le
    linarith only [he,hu,mul_pos hρ hw]
  refine ⟨h₁.trans_le (mul_le_mul_of_nonneg_left hM (by positivity)),?_⟩
  rw [div_lt_div_iff₀ hS hρ,one_mul]
  exact lt_of_mul_lt_mul_right (hl.trans_lt hu) hw.le

private theorem sharp_single (hp : p.saddleRange) (h : Positive.Represents p b)
    (hd : 0 < b.d) (dom : SourceDomain p b) (hm : 5/3 ≤ index p) (ha : 1/2 < p.A)
    (v : Saddle.Flights p) (hv : v.i.duration ≤ v.e.duration) :
    sharpShift p b := by
  have hq := h.q ▸ b.q_pos
  have hk : 0 < p.k := sub_pos.mpr (h.q ▸ b.q_lt)
  obtain ⟨_,hm',hA,hρ⟩ := dom.basic h
  have hS : b.ρ < b.S := by
    have hh := dom.cutoff
    rw [cutoff_eq h] at hh
    nlinarith only [hh,hm,hρ]
  have hF : F p p.A ≤ 0 := by
    apply initial_nonpos hp hq hk
    apply le_trans _ ha.le
    rw [div_le_iff₀ (by positivity),Params.k]
    linarith only [dom.q]
  by_contra hf
  apply hv.not_gt
  apply work_duration h hp hF hd
  apply work_grows_of_bracket hp h
  intro l n z hb
  have hln := z.lower.trans z.upper
  obtain ⟨u,d,hdx,h₁,h₂⟩ := SinhPair.log_derivatives hp hq hk hm' z
  obtain ⟨_,hw,hE,_⟩ := SinhPair.normalized hq hk z.pos hln
  obtain ⟨hrate,hwrate⟩ := u.strong_rate hA.le hm
  let w := SinhPair.w p l n
  let E := SinhPair.E p l n
  let δ := 3*(2-index p)
  have hδ : 0 < δ := by unfold δ; positivity
  have ht : δ*(b.S-b.ρ)*w < E := lt_of_not_ge (fun hh => hf
    (bounds hw b.ρ_pos b.S_pos hδ (w_max hp dom.q hk z)
      (variance hp hq hk z.pos hln) hb hh))
  change -_ ≤ δ*_ at hwrate
  refine ⟨_,?_,(h₂.add (h₁.const_mul (b.S-b.ρ))).sub_const (b.ρ*b.S)⟩
  have hh := mul_lt_mul_of_pos_right ht (mul_pos hdx hrate)
  have hu := mul_le_mul_of_nonneg_left hwrate (mul_pos (mul_pos (sub_pos.mpr hS) hw) hdx).le
  unfold w E at hh
  linarith only [hh,hu]

private theorem strip_single (hp : p.saddleRange) (h : Positive.Represents p b)
    (hd : 0 < b.d) (dom : SourceDomain p b) (s : SinhPair.Strip (index p) p.A)
    (v : Saddle.Flights p) (hv : v.i.duration ≤ v.e.duration) :
    etaZero p b < 1/b.S := by
  have hq := h.q ▸ b.q_pos
  have hk : 0 < p.k := sub_pos.mpr (h.q ▸ b.q_lt)
  have ht := (strip_denominator hp h hd s (dom.ratio hp s)).1
  have he : 0 < stripV p b := by linarith only [ht,hp.1]
  have hS : 1 < b.S := by
    have hh := dom.cutoff
    rw [cutoff_eq h] at hh
    nlinarith only [hh,s.lower]
  have hF : F p p.A ≤ 0 := by
    apply initial_nonpos hp hq hk
    apply le_trans _ (show 1 ≤ p.A by linarith only [s.A_lower])
    rw [div_le_one (by positivity),Params.k]
    linarith only [hq]
  rw [etaZero,div_lt_div_iff₀ he b.S_pos,one_mul]
  by_contra! hf
  apply hv.not_gt
  apply duration_of_crossings hp h hd hF
  intro l n w hw
  apply crossing_of_decrease hp h hd hS w hw
  by_contra! hy
  have hD := SinhPair.level_le hp dom.q hk (show 1 ≤ index p by linarith only [s.lower]) w hy
  have hT := SinhPair.pole_cut hp dom.q hk s w hy
  have hα := shift_residue h hd
  have hβ := beta_pos h hS
  have hSd : S p l < S p n := Real.rpow_lt_rpow w.pos.le (w.lower.trans w.upper) hk
  have hg := w.gap hp hq hk
  rw [hw,sub_self] at hg
  have hgap := (mul_eq_zero.mp hg.symm).resolve_left (sub_pos.mpr hSd).ne'
  unfold dividedGap at hgap
  have hv : 0 < b.u-p.β*level p+p.α/100 := by
    rw [h.u_eq]
    linarith only [hgap,mul_lt_mul_of_neg_left hT hα,mul_le_mul_of_nonneg_left hD hβ.le]
  have hid : (1+p.A)*(b.u-p.β*level p+p.α/100)=b.u*(stripV p b-stripU p b*b.S) := by
    unfold stripU stripV
    linear_combination -(level p)*(beta_eq h) + (1/100)*(alpha_eq h)
  have hpos := mul_pos (show 0 < 1+p.A by linarith only [hp.1]) hv
  rw [hid] at hpos
  exact (sub_pos.mp (pos_of_mul_pos_right hpos b.u_pos.le)).not_ge hf


open FourCycles.Source FourCycles.Source.Right in
private theorem right_single (hp : p.saddleRange) (hc : 1+4*p.k*p.C < 0) (d : One.SourceBounds p b)
    (h : Positive.Represents p b) (hd : 0 < b.d) (z : Saddle.Flights p)
    (hz : z.i.duration ≤ z.e.duration) : Nonempty (Source.Right.Interval p) := by
  rcases Source.Right.dichotomy hp hc d h hd with hy|hy
  · exfalso
    have hq := h.q ▸ b.q_pos
    have hk : 0 < p.k := sub_pos.mpr (h.q ▸ b.q_lt)
    have hq' : -1 < p.q := by linarith only [hq]
    apply hz.not_gt
    have hs : Excursion.Slopes z.i z.e := by
      refine ⟨z.restoring_left (One.shift_residue h hd).le,
        fun _ ht => (One.left_regular hp hq' z ht).differentiableAt,
        fun _ ht => (One.right_regular hp hq' z ht).differentiableAt, ?_⟩
      intro s hs t ht _ _
      have hv := ((left_conditions hp d h hd ht.1).2.1).trans_le (hy s hs.1)
      obtain ⟨hl,hl',_,hld⟩ := all_left hp hq hk ht.1
      obtain ⟨hr',_,hrd⟩ := all_right hp hq hk hs.1
      have hi := (One.W_regular hp hq' hl hl'.ne).comp t hld
      have he := (One.W_regular hp hq' (hp.1.trans hr') hr'.ne').comp s hrd
      rw [mul_inv_cancel_right₀ (heightD_left p hl hl').ne] at hi
      rw [mul_inv_cancel_right₀ (heightD_right p (hp.1.trans hr') hr').ne'] at he
      rw [leftForce,rightForce,hi.deriv,he.deriv] at hv
      obtain ⟨ha,hb,hc'⟩ := z.left t ht
      obtain ⟨hu,hw⟩ := z.right s hs
      rw [← hc',left_inv p hp ha hb.le,← hw,right_inv p hp hu.le] at hv
      rw [(One.left_regular hp hq' z ht).deriv,(One.right_regular hp hq' z hs).deriv]
      exact hv
    exact hs.duration_order z.common.symm
  exact hy

theorem physical_source_profile (hp : p.saddleRange) (hq : 0 < p.q) (hq' : p.q < 1)
    (hc : 1 + 4*p.k*p.C < 0) (ha : p.α < 0)
    {G : Orbit} (hG : G ⊆ upperHalfPlane) {P : ℝ → ℝ} {r : ℝ}
    (hr : ReturnAt p.field G P r) (he : 1 ≤ deriv P r) :
    ∃ b : Positive.Profile, Positive.Represents p b ∧ 0 < b.d ∧
      One.SourceBounds p b ∧ Nonempty (Source.Right.Interval p) := by
  obtain ⟨b,h,_⟩ := positive_one_profile hp hq (sub_pos.mpr hq') hc hG hr he
  have hd : 0 < b.d := by
    have hf := mul_neg_of_pos_of_neg (show 0 < 1+p.A by linarith only [hp.1]) ha
    rw [h.shift_eq] at hf
    exact pos_of_mul_neg_right (neg_of_mul_neg_left hf (add_pos hp.1 b.S_pos).le)
      (neg_nonpos.mpr b.u_pos.le)
  obtain ⟨_,_,hg|hg⟩ := positive_source_domain hp h hd hG hr he
  · obtain ⟨L,_,w,hw⟩ := flights_of_return hp hG hr
    rw [hw, ← Real.exp_zero, Real.exp_le_exp, sub_nonneg] at he
    let v := w.paired hp
    have hb : One.SourceBounds p b :=
      ⟨hg, fun hm hA => sharp_single hp h hd hg hm hA v he,
       fun s => strip_single hp h hd hg s v he⟩
    exact ⟨b,h,hd,hb,right_single hp hc hb h hd v he⟩
  exact False.elim (hc.not_ge hg.2.1)

/-- Physical cubic sign without any assumption on the number of orbits. -/
theorem single_source (hp : p.saddleRange) (hq : 0 < p.q) (hq' : p.q < 1)
    (hc : 1 + 4*p.k*p.C < 0) (ha : p.α < 0)
    {G : Orbit} (hG : G ⊆ upperHalfPlane) {P : ℝ → ℝ} {r : ℝ}
    (hr : ReturnAt p.field G P r) (ht : Contact P r) :
    iteratedDeriv 3 (P-id) r < 0 := by
  obtain ⟨b,h,hd,hb,⟨a⟩⟩ := physical_source_profile hp hq hq' hc ha hG hr ht.tangent.ge
  exact ordinary_profile hp h hd hb a hG hr ht

end
end ChamberInputs
