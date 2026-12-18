import OppDuration261
import OffsetRaw261
open Set
noncomputable section
namespace Chambers.Opposite
open FourCycles
open FourCycles.Perko.Chart
variable {p : DoubleParams} {m : Plane}

theorem Shape.exponent (h : Shape p) (ht : m.2 ≠ 1) (g : p.Graph m.2) :
    0 < (m.2-1)*g.exponent := by
  rcases lt_or_gt_of_ne ht with ha|ha
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr ha) (h.attracts g ha)
  exact mul_pos (sub_pos.mpr ha) (h.repels g ha)

theorem Shape.unique (h : Shape p) (hm : 0 < m.2) (ht : m.2 ≠ 1) :
    (p.field.nest m).Subsingleton :=
  h.toShape.nest hm (sub_ne_zero.mpr ht) (h.exponent ht)

theorem Shape.multiplier (h : Shape p) (hm : 0 < m.2) (ht : m.2 ≠ 1)
    {G : Orbit} (hz : p.field.eval m = 0) (hg : Surrounds G m)
    {P : ℝ → ℝ} {r : ℝ} (hP : ReturnAt p.field G P r) : deriv P r ≠ 1 := by
  obtain ⟨t,hu,z,hz',hp,he,hn,hi⟩ := hP.multiplier
  let L : Loop p.chart.field := ⟨z,hz',⟨t/2,0,hn _ ⟨by linarith,by linarith⟩⟩,t,hu,hp⟩
  have ha : Surrounds (range L.z) m := he.symm ▸ hg
  obtain ⟨s⟩ := frame.nonempty_span L p.chart.hor_T
  obtain ⟨g,_,_,hc⟩ := p.graph_of_offset h.opp L s (Offset.above L ha hm) ha hz
  have hh := DoubleParams.span_integral_eq s hn
  have hv : deriv P r = Real.exp g.exponent := hi.trans (congrArg Real.exp (hc.trans hh).symm)
  rw [hv]
  intro hw
  exact (right_ne_zero_of_mul (h.exponent ht g).ne') (Real.exp_injective (by simpa using hw))

theorem Shape.hyperbolic (h : Shape p) (hm : 0 < m.2) (ht : m.2 ≠ 1)
    {G : Orbit} (hz : p.field.eval m = 0) (hg : Surrounds G m) (he : p.field.PeriodicOrbit G) :
    p.field.hyperbolic G := by
  obtain ⟨t⟩ := Retention.section_exists he
  exact ⟨_,_,t.return_at he,h.multiplier hm ht hz hg (t.return_at he)⟩

end Chambers.Opposite
