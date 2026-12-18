/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import FourCycles.OneWaves
import FourCycles.CubicOrdinary
import FourCycles.CubicReflected
import FourCycles.MidRightData
import FourCycles.MidPower
import FourCycles.EnergyTransit
import FourCycles.Passage

/-!
Physical return signs obtained by applying the two cubic comparison
theorems of agerko1729/hilbert-16-quadratic at
6d37592575d94f88fe62dfdfc4c5bff25506a7fd. Neither theorem assumes
four cycles. The middle-chart sign uses the single orbit in the contact.
-/

open FourCycles Set FourCycles.Saddle FourCycles.Return
namespace ChamberInputs
noncomputable section

variable {p : Params} {P : ℝ → ℝ} {r : ℝ}

private theorem pair_for_orbit (hp : p.saddleRange) {G : Orbit}
    (hG : G ⊆ upperHalfPlane) (hr : ReturnAt p.field G P r) :
    ∃ L : Loop p.field, range L.z = G ∧ ∃ v : RayPair p hp L,
      Nonempty (EnergyPair (rayLine p hp) P r v.E v.H v.B L.T) := by
  obtain ⟨T,hT,z,hz,hper,hzG,hno,_⟩ := hr.multiplier
  let L : Loop p.field := ⟨z,hz,⟨T/2,0,hno _ ⟨by linarith,by linarith⟩⟩,T,hT,hper⟩
  have he : range L.z = G := hzG
  have hh : ∀ t, 0 < (L.z t).2 := fun t => hG (he ▸ mem_range_self t)
  obtain ⟨v⟩ := ray_pair p hp L hno hh
  exact ⟨L,he,v,v.pair (he.symm ▸ hr) hno⟩

private theorem jet {F : FourCycles.Field} {l : EnergyLine F} {E B T H : ℝ}
    (s : EnergyPair l P r E H B T) (hr : ContDiffAt ℝ 3 P r) (ht : Contact P r) :
    (s.i.M-s.o.M) E = 0 ∧ deriv (s.i.M-s.o.M) E = 0 ∧
      iteratedDeriv 2 (s.i.M-s.o.M) E = 0 ∧
      ∃ k : ℝ, 0 < k ∧ iteratedDeriv 3 (P-id) r = k * iteratedDeriv 3 (s.i.M-s.o.M) E := by
  have h := return_transfer (MI := s.i.M) (MO := s.o.M) (χ := s.χ)
    (by rw [s.initial]; exact s.i.smooth_map.of_le le_top)
    (by rw [s.initial]; exact s.o.smooth_map.of_le le_top) s.smooth hr
    s.regular (by rw [s.initial]; exact EnergyArc.increasing s.o s.start s.finish)
    s.identity ht.fixed ht.tangent ht.flat
  rw [s.initial] at h
  have ho := EnergyArc.increasing s.o s.start s.finish
  refine ⟨h.1,h.2.1,h.2.2.1, (deriv s.χ r)^2 / deriv s.o.M E,
    div_pos (sq_pos_of_ne_zero s.regular) ho, ?_⟩
  rw [displacement_higher (n := 3) (by decide) hr, h.2.2.2]
  ring

private theorem lower_end (hp : p.saddleRange) {L : Loop p.field}
    (v : RayPair p hp L) (s : EnergyPair (rayLine p hp) P r v.E v.H v.B L.T) :
    0 < (Saddle.Measure.lower p).y (rayI p hp v s).v.h := by
  have he : (rayI p hp v s).v.h = p.A-v.rows.l := (rayI p hp v s).height
  rw [he]
  change 0 < p.A+(-1)*(p.A-v.rows.l)
  linarith only [v.rows.low]

theorem ordinary_profile (hp : p.saddleRange) {z : Positive.Profile}
    (h : Positive.Represents p z) (hd : 0 < z.d) (bd : One.SourceBounds p z)
    (a : Source.Right.Interval p) {G : Orbit} (hG : G ⊆ upperHalfPlane)
    (hr : ReturnAt p.field G P r) (ht : Contact P r) :
    iteratedDeriv 3 (P-id) r < 0 := by
  obtain ⟨L,_,v,⟨s⟩⟩ := pair_for_orbit hp hG hr
  have tt := (s.third hr.smooth ht).1
  have hq : p.q ≠ -1 := by have hpos := h.q ▸ z.q_pos; linarith only [hpos]
  let i := rayI p hp v s
  let o := rayO p hp v s
  let f := Saddle.Measure.inner i hp hq (lower_end hp v s)
  let g := Saddle.Measure.outer o hp hq
  have ext : Cubic.Ordinary.Exterior (i.wave f rfl) p.γ :=
    Source.exterior hp bd h hd rfl rfl
  have int : Cubic.Ordinary.Interior (o.wave g tt) p.γ a.low a.turn :=
    Source.interior hp bd h hd a rfl rfl
  obtain ⟨h0,h1,h2,k,hk,he⟩ := jet s hr.smooth ht
  have hneg : s.o.M - s.i.M = -(s.i.M - s.o.M) := (neg_sub _ _).symm
  have h0' : (s.o.M - s.i.M) v.E = 0 := by rw [hneg,Pi.neg_apply,h0,neg_zero]
  have h1' : deriv (s.o.M - s.i.M) v.E = 0 := by rw [hneg,deriv.neg,h1,neg_zero]
  have h2' : iteratedDeriv 2 (s.o.M - s.i.M) v.E = 0 := by rw [hneg,iteratedDeriv_neg,h2,neg_zero]
  have h3 := Cubic.Ordinary.contact (Cubic.Ordinary.of_data i f rfl)
    (Cubic.Ordinary.of_data o g tt) ext int
    (s.i.smooth_map.of_le le_top) (s.o.smooth_map.of_le le_top) h0' h1' h2'
  rw [hneg,iteratedDeriv_neg,neg_pos] at h3
  rw [he]
  exact mul_neg_of_pos_of_neg hk h3

/-- One angular direction. The source nest has at least two distinct images.
The sign applies to *any* first return in the upper half-plane. -/
theorem ordinary_source (hp : p.saddleRange) (hdisc : 1+4*p.k*p.C < 0)
    (hsrc : p.α < 0) {m : Plane} (hy : 0 < m.2)
    (hn : ¬ (p.field.nest m).Subsingleton)
    {G : Orbit} (hG : G ⊆ upperHalfPlane)
    (hr : ReturnAt p.field G P r) (ht : Contact P r) :
    iteratedDeriv 3 (P-id) r < 0 := by
  have hm := regular_nest hp hy
  obtain ⟨z,h,_,_⟩ := One.remaining hp hdisc hm hn
  have hd : 0 < z.d := by
    have hv := mul_neg_of_pos_of_neg (show 0 < 1+p.A by linarith only [hp.1]) hsrc
    rw [h.shift_eq] at hv
    exact pos_of_mul_neg_right (neg_of_mul_neg_left hv (add_pos hp.1 z.S_pos).le)
      (neg_nonpos.mpr z.u_pos.le)
  have bd := One.source_bounds hp hdisc h hd hm hn
  obtain ⟨a⟩ := Source.Right.necessary hp hdisc bd h hd hm hn
  exact ordinary_profile hp h hd bd a hG hr ht

/-- At a middle-chart contact the gate follows from that orbit alone. -/
theorem middle_gate (H : Saddle.Middle.Range p) {G : Orbit} (hG : G ⊆ upperHalfPlane)
    (hr : ReturnAt p.field G P r) (hn : deriv P r = 1) : Saddle.Middle.Gate p := by
  by_contra h
  obtain ⟨L,_,v,he⟩ := flights_of_return H.reg hG hr
  have hv := H.repels h (v.paired H.reg)
  have hz := Real.exp_lt_exp.mpr (sub_pos.mpr hv)
  rw [Real.exp_zero, ← he, hn] at hz
  exact lt_irrefl _ hz

private theorem force_above (hp : p.saddleRange) {L : Loop p.field}
    (v : RayPair p hp L) {a : Plane} (hG : range L.z ⊆ upperHalfPlane)
    (ha : Surrounds (range L.z) a) (hf : p.field.eval a = 0) (hA : a.2 < p.A) :
    ∀ y ∈ Icc p.A v.rows.h, p.R y < 0 := by
  have hpos : ∀ t, 0 < (L.z t).2 := fun t => hG (mem_range_self t)
  obtain ⟨w⟩ := hor.nonempty_span L (hor_T p)
  have hq (t : ℝ) : (((chart p).backChange.tour L).z t).2 = (L.z (-t)).2 := by
    change ((chart p).backChange.map (L.z ((-1)*t))).2 = _
    rw [neg_one_mul,Perko.Chart.back_apply]
  have hh : v.rows.h ≤ (L.z w.b).2 := by
    have hv := w.hi (-(v.rows.u v.rows.h))
    simp only [Perko.Chart.height] at hv
    rw [←hq] at hv
    exact (v.rows.uy _ (right_mem_Icc.mpr v.rows.lh.le)).symm.trans_le hv
  exact fun y hy => (restoring_signs L hp.2.2.2 hpos w a ha hf).2 y
    ⟨hA.trans_le hy.1,hy.2.trans hh⟩

private theorem left_test (h : Saddle.Middle.Gate p) {t : ℝ}
    (q : Response.Order.Wave t) (hs : q.S = slope p ∘ left p) :
    Cubic.Reflected.Left q p.γ := by
  have hb (x : ℝ) (hx : 0 < x) : ContDiffAt ℝ 2 q.S x ∧
      p.γ < q.S x ∧ deriv q.S x < 0 ∧
      iteratedDeriv 2 (Cubic.Reflected.power ∘ q.S) x < 0 := by
    have he := h.left_power 1 ⟨zero_lt_one,le_rfl⟩ x hx
    rw [hs]
    simpa only [sub_self,zero_mul,one_mul,zero_add,Function.comp_def] using he
  refine ⟨h.toRange.gamma.le,p.gamma_lt_quarter h.reg.2.2.2,
    fun x hx => (hb x hx.1).2.1,fun x hx => (hb x hx.1).1,
    fun x hx => (hb x hx.1).2.2.1,fun x hx => (hb x hx.1).2.2.2⟩

/-- In the middle chart the forward sign is positive. Inverting the return
gives the negative sign for the original source. -/
theorem reflected_middle (hp : p.saddleRange) (hq : 1 < p.q) (hC : p.C < 0)
    (hc : p.contactAt P r) : 0 < iteratedDeriv 3 (P-id) r := by
  obtain ⟨a,G,hya,hf,hG,ha,hr,ht⟩ := hc
  obtain ⟨L,he,v,⟨s⟩⟩ := pair_for_orbit hp hG hr
  have hA : a.2 < p.A := by
    have hh := hf.2
    rw [Params.mark_trace hp hya hf.1.1, Params.h, div_neg_iff] at hh
    rcases hh with hh|hh
    · linarith only [hya,hh.2]
    exact sub_neg.mp (neg_of_mul_neg_left hh.1 (by linarith only [hya]))
  have hs := force_above hp v (he.symm ▸ hG) (he.symm ▸ ha) hf.1.1 hA
  have hα : 0 < p.α := div_pos (neg_pos.mpr (hs _ ⟨le_rfl,v.middle.2.le⟩))
    (by linarith only [hp.1])
  have h := middle_gate ⟨hp,hq,hC,hα⟩ hG hr ht.tangent
  have tt := (s.third hr.smooth ht).1
  let i := rayI p hp v s
  let o := rayO p hp v s
  let f := Saddle.Measure.inner i hp h.toRange.index (lower_end hp v s)
  let g := Saddle.Measure.outer o hp h.toRange.index
  let w := o.wave g tt
  have hy : w.U 0 = height p v.rows.h := by
    change height p ((Saddle.Measure.upper p).y (o.v.X 0)) = _
    rw [o.v.Xstop, o.height]
    change height p (p.A+1*(v.rows.h-p.A)) = _
    rw [one_mul,add_sub_cancel]
  have hw (t : ℝ) (ht' : t ∈ Ioo 0 (w.U 0)) : 0 < w.W t := by
    obtain ⟨hl,hu,_,_⟩ := right_spec p hp v.middle.2 ⟨ht'.1,ht'.2.le.trans_eq hy⟩
    have hpos := hp.1.trans hl
    have hneg := hs _ ⟨hl.le,hu⟩
    exact div_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos (S_pos _ hpos)) hneg)
      (mul_pos (sub_pos.mpr hl) (add_pos zero_lt_one hpos))
  have hleft := left_test h (i.wave f rfl) rfl
  obtain ⟨K,d,hright,_⟩ := h.right_profile v.middle.2 (q := w) rfl hy hw
  obtain ⟨h0,h1,h2,k,hk,hj⟩ := jet s hr.smooth ht
  have h3 := Cubic.Reflected.contact (Cubic.Reflected.of_data i f rfl)
    (Cubic.Reflected.of_data o g tt) hleft hright
    (s.i.smooth_map.of_le le_top) (s.o.smooth_map.of_le le_top) h0 h1 h2
  rw [hj]
  exact mul_pos hk h3

end
end ChamberInputs

