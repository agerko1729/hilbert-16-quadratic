import DegreeZeroTests261
import OppNest261

/-! Return tests for opposite damping roots, in test time.
Applied to every periodic image, with no isolation hypothesis. -/
open Set
noncomputable section
namespace Chambers.Tests
open FourCycles
variable {p : Params} {L : Loop p.field} {m : Plane} {G : Orbit} {P : ℝ → ℝ} {r : ℝ}

open One in
theorem nonpositive_alpha (hp : p.oneDirection) (hq : p.q < 0)
    (s : Saddle.Flights p) : p.α ≤ 0 := by
  rcases hp.2.2.1.lt_or_gt with hl|hl
  · rcases lt_or_ge p.q (-1) with hu|hu
    · exact (low_source hp hu s).le
    have hc : c₁ p ≤ 0 := by
      apply mul_nonpos_of_nonpos_of_nonneg _ (sq_nonneg p.t)
      linarith only [hu,mul_neg_of_neg_of_pos (show 1+2*p.q < 0 by linarith) hp.1]
    exact (monotone_source hp hq (fun _ hy => derivative_positive hp hq hc hy) s).le
  exact sink_impossible hp hl hq s

theorem one_multiplier (hp : p.oneDirection) (hq : p.q < 0)
    (hG : G ⊆ upperHalfPlane) (h : ReturnAt p.field G P r) :
    p.α ≤ 0 ∧ deriv P r < 1 := by
  have hr := p.saddleRange_of_cases (.inr hp)
  obtain ⟨_,_,d,hd⟩ := Saddle.flights_of_return hr hG h
  refine ⟨nonpositive_alpha hp hq (d.paired hr),?_⟩
  rw [hd,←Real.exp_zero,Real.exp_lt_exp,sub_neg]
  exact ChamberInputs.one_negative_duration hp hq (d.paired hr)

theorem three_multiplier (hp : p.indefinite) (hb : p.β ≤ p.θ)
    (hG : G ⊆ upperHalfPlane) (h : ReturnAt p.field G P r) :
    0 < p.α ∧ 1 < deriv P r := by
  have hr := p.saddleRange_of_cases (.inl hp)
  obtain ⟨_,_,d,hd⟩ := Saddle.flights_of_return hr hG h
  have ha : 0 < p.α := lt_of_not_ge fun hh =>
    (Saddle.source_test p hp hh (d.paired hr).matched).1.not_ge hb
  refine ⟨ha,?_⟩
  rw [hd,←Real.exp_zero,Real.exp_lt_exp,sub_pos]
  exact (d.paired hr).duration_order hp ha hb

theorem data (h : p.saddleRange) (he : p.field.eval m = 0) (hy : 0 < m.2) :
    p.R m.2 = 0 ∧ p.field.trace m = p.h m.2 := by
  have hq := h.2.2.2
  have ht := congrArg Prod.snd he
  simp [Params.field,Field.eval,Poly.eval] at ht
  have hv : m.1 = p.xNull m.2 := by
    unfold Params.xNull
    field_simp at ht ⊢
    linarith only [ht]
  constructor
  · rw [Params.R,←hv]
    have hh := congrArg Prod.fst he
    simp [Params.field,Field.eval,Poly.eval] at hh
    linarith only [hh]
  simp [Params.h,Field.trace,Params.field,Poly.dx,Poly.dy,hv,Params.xNull]
  field_simp; ring

theorem sides (h : p.saddleRange) (he : p.field.eval m = 0) (hy : 0 < m.2)
    (hg : p.field.PeriodicOrbit G) (hm : Surrounds G m) :
    G ⊆ upperHalfPlane ∧ Saddle.matched p ∧
    (p.α < 0 → 0 < p.field.trace m) ∧ (0 < p.α → p.field.trace m < 0) := by
  obtain ⟨z,hz,hn,⟨t,ht,hp⟩,rfl⟩ := hg
  let L : Loop p.field := ⟨z,hz,hn,t,ht,hp⟩
  obtain ⟨d⟩ := Saddle.nonempty_twoArcs_of_range h.1 h.2.2.2 L hy hm
  have ha := d.straddle
  refine ⟨by rintro _ ⟨u,rfl⟩; exact d.pos _,(d.paired h).matched,?_⟩
  obtain ⟨s⟩ := Saddle.hor.nonempty_span L (Saddle.hor_T p)
  obtain ⟨hl,hr⟩ := Saddle.restoring_signs L h.2.2.2 d.pos s m hm he
  have hh := data h he hy
  have hu : 0<1+p.A := by linarith [h.1]
  rw [hh.2]
  constructor
  · intro hw
    have he : p.A < m.2 := by
      rcases lt_trichotomy p.A m.2 with h'|h'|h'
      · exact h'
      · simp [Params.α,h',hh.1] at hw
      have hb : (L.z d.b).2 ≤ (L.z s.b).2 := by
        simpa only [Perko.Chart.height] using! s.hi d.b
      exact (hw.not_gt (div_pos (neg_pos.mpr (hr _ ⟨h',ha.2.le.trans hb⟩)) hu)).elim
    exact div_pos (mul_pos (sub_pos.mpr he) (by linarith)) hy
  intro hw
  have he : m.2 < p.A := by
    rcases lt_trichotomy m.2 p.A with h'|h'|h'
    · exact h'
    · simp [Params.α,←h',hh.1] at hw
    have hb : (L.z s.a).2 ≤ (L.z d.a).2 := by
      simpa only [Perko.Chart.height] using! s.lo d.a
    exact (hw.not_gt (div_neg_of_neg_of_pos (neg_neg_of_pos (hl _ ⟨hb.trans ha.1.le,h'⟩)) hu)).elim
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr he) (by linarith)) hy

end Chambers.Tests
