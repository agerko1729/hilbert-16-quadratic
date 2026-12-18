import AscendWideAdvance261
import AscendTerminal261
import AscendFocal261
import WeakExterior261

/-! At a weak mark with nonnegative first focal quantity, every
outer orbit is a strict attractor in the one-direction chart. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles One Confinement One.Stable
open Bautin (model)
variable {p : Params}

namespace WideLast
variable {E : ℝ} (h : WideLast p E) (hp : LargerSide p) (he : E≤3*p.C) (ho : h.Clear)
include h hp he ho
theorem at_vertex : h.src=vertex h.chart :=
  (wide_vertex h.range h.zero h.upper (h.weak hp he ho)).1

theorem focused : Focused h.chart := by
  have hn := (wide_vertex h.range h.zero h.upper (h.weak hp he ho)).2
  have hd := (h.box.cap_zero h.range h.left.soft h.zero h.above).2
  rw [h.at_vertex hp he ho] at hd
  have ht := h.box.toRepresents.u_eq
  have ha := h.range.pos
  exact ⟨⟨h.range.hp,h.range.left,sub_pos.mpr h.range.right,hn,
    neg_pos.mp (ht ▸ h.B.u_pos),div_pos (h.box.opposite ⟨le_rfl,by norm_num⟩) (add_pos zero_lt_one ha)⟩,hd⟩

theorem simple (hf : 0≤Hopf.first (model h.chart) h.src) : Hopf.SimpleMark (model h.chart) h.src := by
  have hs := h.box.pure h.range h.left
  have hh := h.focused hp he ho
  rw [h.at_vertex hp he ho] at hf
  have h₀ : vel (model h.chart) h.src=0 := (evalu _ _).symm.trans h.zero
  refine ⟨h₀,hs _ h₀,(trace _ _).symm.trans (h.weak hp he ho),
    fun x hx => (hs x hx).ne',h.range.infinity,ho,?_,?_⟩
  · apply Capture.nonneutral_of_hyperbolic
    simp only [model_field]
    intro G hg
    have hz : ∃ z, h.chart.field.eval z=0 ∧ Surrounds G z := by
      obtain ⟨z,hz,hu,⟨T,hT,hp⟩,rfl⟩ := hg
      exact (show Loop h.chart.field from ⟨z,hz,hu,T,hT,hp⟩).encloses
    obtain ⟨z,hz,hu⟩ := hz
    rcases h.box.split_zero h.range h.left h.zero h.above hz with hv|rfl
    · exact h.box.back hg hz hv hu
    obtain ⟨s⟩ := Retention.section_exists hg
    exact ⟨_,_,s.return_at hg,(hh.strict hf (upper_orbit hg hu hz h.upper) (s.return_at hg)).ne⟩
  intro q hq _ ht
  rw [←evalu] at hq
  rw [←trace] at ht
  rcases h.box.split_zero h.range h.left h.zero h.above hq with hv|rfl
  · exact ((h.box.lower_zero h.range hq hv).2.2.ne ht).elim
  rfl

end WideLast
end Chambers.Ascend
