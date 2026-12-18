import AscendFlatSlide261
import AscendFlatStop261

/-! At a weak dual maximum even an opposite saddle
wall cannot obstruct ascent before order three. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.WideLast
open FourCycles (Params)
open Bautin (model)
open FlatSheet (slide)
variable {p : Params} {E : ℝ} (h : WideLast p E) (hp : LargerSide p) (hd : h.Dual)
    (ht : h.chart.field.trace h.src=0)
include hp hd ht

theorem weak_strength : Focused.strength h.chart=5 := by
  have h₅ : Focused.strength h.chart≤5 := h.box.ceiling_strength h.range
  rcases h₅.eq_or_lt with h₅|h₅
  · exact h₅
  exfalso
  obtain ⟨s⟩ := h.roof_limits (h.no_front hp hd)
  have hz := first_flat s hp hd ht
  have hc := middle_zero s hp ht hz
  have hh := outer_survives s hp ht hz h₅
  have hf := h.focused_of_trace ht
  have hv : h.src=vertex h.chart := (wide_vertex h.range h.zero h.upper ht).1
  rw [hv] at hz hh
  obtain ⟨X,R,hs⟩ := hf.signs hz.ge hh
  obtain ⟨a⟩ := FlatSheet.exists_mark hf h.range
  have hm := a.move hs h₅ hz
  have hg := a.finish hs hz
  obtain ⟨T,hT,hm⟩ := Motion.duration (hm.and (continuousAt_snd.eventually hg))
  have h₀ : 0≤height p h.u := by
    change 0≤height (fit p h.u) (base (fit p h.u))
    rw [←height_eq h.range.hp]
    exact h.box.weak
  apply FlatSheet.stop h hp hd hT h₀ _ ((hm.self_of_nhds T ⟨hT.le,le_rfl⟩).2 hT)
  have hx : Tendsto (fun n => ((h.nests n).c,h.v n)) tail (𝓝 ((0:ℝ),base h.chart)) := by
    rw [←hc];exact s.cc.prodMk_nhds h.near
  have ha : Tendsto (fun n => (h.v n,h.a n)) tail (𝓝 (base h.chart,vertex h.chart)) := by
    rw [←hv];exact h.near.prodMk_nhds h.src_lim
  filter_upwards [hx.eventually hm,ha.eventually a.single] with n hm ha t hte
  have hu := h.mirror n hp
  have hi := (wide_alpha hu).mp ((h.nests n).larger_source hu).2
  have he := ha (h.nests n).mid.zero
  apply (hm t ⟨hte.1.le,hte.2⟩).1 hte.1 (h.nests n).mid.ray.pos hi
  change FourCycles.Confinement.delta (fit p (h.v n)).field (a.map (h.v n)) _=0
  change a.map (h.v n)=h.a n at he
  rw [he]
  exact sub_eq_zero.mpr (h.nests n).mid.fix

theorem weak_septic : Hopf.first (model h.chart) h.src=0 ∧
    Hopf.second (model h.chart) h.src=0 ∧ Hopf.third (model h.chart) h.src<0 := by
  obtain ⟨s⟩ := h.roof_limits (h.no_front hp hd)
  have hz := first_flat s hp hd ht
  refine ⟨hz,?_⟩
  rw [(wide_vertex h.range h.zero h.upper ht).1] at hz ⊢
  exact (h.focused_of_trace ht).third hz (h.weak_strength hp hd ht)

end Chambers.Ascend.WideLast