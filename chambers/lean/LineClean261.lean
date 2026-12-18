import CleanMove261
import LineNormal261

/-! Strict multipliers on the invariant-line stratum.
No isolation of the initial orbit is necessary. -/
open Set
noncomputable section
namespace Chambers.Line
open FourCycles
open FourCycles.Perko.Chart
variable {p : DoubleParams} {m : Plane}

theorem Shape.center (h : Shape p) (L : Loop p.field)
    (hh : p.field.eval m=0) (hX : Surrounds (range L.z) m) :
    0 < m.2 ∧ m.1 = 0 ∧ p.R m.2 = 0 ∧ p.field.trace m = 1-m.2 := by
  obtain ⟨s,hs⟩ := (frame.surrounds_level (show Surrounds (range L.z) m from hX)).1
  simp only [height] at hs
  have hp := (h.upper L s).trans hs
  have ha := congrArg Prod.snd hh
  have hb := congrArg Prod.fst hh
  have hm : m.1 = 0 := by
    simpa [Field.eval,DoubleParams.field,DoubleParams.chart,Perko.Chart.field,Poly.eval,h.zero,hp.ne'] using ha
  refine ⟨hp,hm,?_,?_⟩
  · rw [h.R]
    simp [Field.eval,DoubleParams.field,DoubleParams.chart,Perko.Chart.field,Poly.eval,hm] at hb
    linarith
  simp [Field.trace,DoubleParams.field,DoubleParams.chart,Perko.Chart.field,Poly.dx,Poly.dy,h.zero,hm]
  ring

theorem Shape.clean (h : Shape p) (he : p.field.eval m=0) (ht : p.field.trace m≠0) :
    Tests.Clean p.field m := by
  intro G hs P x hP hn
  obtain ⟨t,ht',z,hz,hper,e,hno,hder⟩ := hP.multiplier
  let L : Loop p.field := ⟨z,hz,⟨t/2,0,hno _ ⟨by linarith,by linarith⟩⟩,t,ht',hper⟩
  have hc : Surrounds (range L.z) m := e.symm ▸ hs
  obtain ⟨_,_,hr,htr⟩ := h.center L he hc
  obtain ⟨s⟩ := frame.nonempty_span L p.chart.hor_T
  obtain ⟨g,_,_,hg⟩ := p.graph_of_line h.zero L s (h.upper L) hc he
  have h' := DoubleParams.span_integral_eq s hno
  have hd : deriv P x = Real.exp g.exponent := hder.trans (congrArg Real.exp (hg.trans h').symm)
  rw [hd,←Real.exp_zero,Real.exp_eq_exp] at hn
  rw [htr] at ht
  rcases lt_or_gt_of_ne (sub_ne_zero.mp ht) with hv|hv
  · exact (h.repels _ hr hv).ne' hn
  exact (h.attracts _ hr hv).ne hn

end Chambers.Line
