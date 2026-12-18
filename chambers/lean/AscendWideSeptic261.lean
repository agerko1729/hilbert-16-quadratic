import AscendQuintic261
import AscendWideSheet261
import AscendWideWeakCut261

/-! Every saturated upper chamber in the mixed chart with a circuit-free maximum
accumulates at a cleared weak focus of order three. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open Bautin (model)
variable {p : Params}

namespace WideLast
variable {E : ℝ} (h : WideLast p E) (hp : LargerSide p) (he : E≤3*p.C) (ho : h.Clear)

include hp in
theorem access : (model h.chart,h.src)∈closure {z | z∈fired ∧ JoinedIn U (model p) z.1} :=
  mem_closure_of_tendsto h.lands (Eventually.of_forall
    (fun n => ⟨(h.nests n).larger_fired (h.mirror n hp) (h.members n).2.2.1.target_mem,(h.members n).2.2.1⟩))

include hp he ho in
theorem full : Focused.strength h.chart=5 := by
  have hu : Focused.strength h.chart≤5 := h.box.ceiling_strength h.range
  rcases hu.eq_or_lt with ht|ht
  · exact ht
  have h₁ := h.first_zero hp he ho
  have hf := h.focused hp he ho
  have hh := h.at_vertex hp he ho
  have hv : Hopf.first (model h.chart) (vertex h.chart)=0 := hh ▸ h₁
  have h₂ := hf.second hv ht
  rw [←hh] at h₂
  have hb : ((field (model h.chart)).nest h.src).encard≤1 := by
    rw [model_field]
    exact hf.unique hv.ge h.upper h.zero
  obtain ⟨hc,V,hV,hconn⟩ := quintic_end (h.simple hp he ho h₁.ge) h₁ h₂ hb
    (closure_mono (fun _ hz => hz.1) (h.access hp))
  obtain ⟨z,hz,hr,hjoin⟩ := mem_closure_iff_nhds.mp (h.access hp) V hV
  rw [hh,model_field] at hc
  have hg := Filter.inter_mem hV (h.clear_space ho)
  rw [hh] at hg
  obtain ⟨v,a,ha,hb,⟨hm,hg⟩,⟨s⟩⟩ := hf.wide_above h.range hv hc hg
  obtain ⟨hn,hb'⟩ := hg v rfl
  have hq := larger_fit h.range (h.range.pos.trans ha)
  have hj := hjoin.trans (hconn z ⟨hr,hz⟩ (model (fit h.chart v),a) ⟨s.larger_fired hq (s.full_regular hq hb' hn),hm⟩)
  have hg : v∈wideEligible p E := ⟨h.initial.trans ha.le,h.barrier.trans hb.le,hj,hb',a,⟨s⟩⟩
  exact (ha.not_ge (h.greatest v hg)).elim

include hp he ho in
theorem septic : Hopf.SimpleMark (model h.chart) h.src ∧ Hopf.first (model h.chart) h.src=0 ∧
    Hopf.second (model h.chart) h.src=0 ∧ Hopf.third (model h.chart) h.src<0 := by
  have h₁ := h.first_zero hp he ho
  refine ⟨h.simple hp he ho h₁.ge,h₁,?_⟩
  rw [h.at_vertex hp he ho] at h₁ ⊢
  exact (h.focused hp he ho).third h₁ (h.full hp he ho)

end WideLast
end Chambers.Ascend
