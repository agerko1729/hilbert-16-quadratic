import AscendRoofEscape261
import AscendRailDark261

/-! Single-nest strong triples reach the trace locus.
An opposite connection at trace forces a large index. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.WideLast
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open Bautin (model)
open Bautin.Sky (Flight)
variable {p : Params} {E : ℝ} (h : WideLast p E) (hp : LargerSide p)

include hp in
theorem single_trace (hs : h.Single) (he : E<sunken p) (he' : E≤3*p.C) :
    h.chart.field.trace h.src=0 := by
  rcases h.tr_nonneg.eq_or_lt with ht|ht
  · exact ht.symm
  have hc := h.strong_front hp ht
  by_cases hb : h.Clear
  · exact h.weak hp he' hb
  obtain ⟨u⟩ := (h.range.circuit_emits (h.box.pure h.range h.left) (not_not.mp hb)).resolve_left hc
  obtain ⟨s⟩ := h.roof_limits hc
  exact (escape_back s hp hs he u ht).elim

include hp in
theorem wall_index (ht : h.chart.field.trace h.src=0) (u : Flight h.chart.flipped) :
    1/2≤h.chart.q := by
  obtain ⟨b,hb,_,hz⟩ := Bautin.Sky.at_wall h.range h.box u (Bautin.Sky.front_cut h.range u (h.back_first hp u))
  have he : h.chart.α=0 := (wide_vertex h.range h.zero h.upper ht).2
  have hW : FourCycles.Positive.Represents h.chart h.B := h.box.toRepresents
  have hv := hW.shift_eq
  have hA := h.range.pos
  change 0<h.chart.A at hA
  have hr : h.B.ρ=h.chart.A := by
    rw [he,mul_zero,eq_comm,mul_eq_zero] at hv
    have hr := hv.resolve_right (add_pos hA h.B.S_pos).ne'
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hr).resolve_left (neg_neg_of_pos h.B.u_pos).ne)).trans hW.A
  have hq : 0<h.chart.q := h.range.left
  have hi : h.chart.q<1 := h.range.right
  rw [hr,hW.A,hW.q] at hz
  by_contra! hn
  have hidx : 1 < (1-h.chart.q)/h.chart.q := (lt_div_iff₀ hq).mpr (by linarith only [hn])
  have hS : 9<h.B.S := by nlinarith only [hidx,show (1+2*((1-h.chart.q)/h.chart.q))^2≤h.B.S from h.box.cutoff]
  rcases hz with hz|hz
  · have hg : (1+3*h.chart.q)/(1+h.chart.q)<2 :=
      (div_lt_iff₀ (by positivity)).mpr (by linarith)
    have hu : b*h.B.S<2 := lt_of_mul_lt_mul_right (by
      have hh := hz.trans_lt (mul_lt_mul_of_pos_right hg hA)
      linarith only [hh]) hA.le
    nlinarith only [hb,hS,hu]
  have ha : h.chart.A<2 := h.box.radius
  linarith only [ha,hA,hS,hz,mul_le_mul_of_nonneg_right hb (show 0≤h.B.S-h.chart.A by linarith)]

end Chambers.Ascend.WideLast