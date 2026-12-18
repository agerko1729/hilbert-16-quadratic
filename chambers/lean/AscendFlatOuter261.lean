import AscendDualCorner261

/-! At a weak quintic limit the middle radius collapses
and an attracting upper exterior crossing survives. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.WideLast
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open Bautin (model)
variable {p : Params} {E : ℝ} {h : WideLast p E}
variable (s : h.Radii) (hp : LargerSide p) (ht : h.chart.field.trace h.src=0)
  (h₁ : Hopf.first (model h.chart) h.src=0)
include s hp ht h₁

theorem middle_zero : s.c=0 := by
  rcases s.mid with he|he
  · exact he.1
  obtain ⟨a,ha,hs,_,he'⟩ := h.graph
  have hh := (s.mid_slopes hp ha hs he' he).2
  rw [(wide_vertex h.range h.zero h.upper ht).1] at h₁
  exact (((h.focused_of_trace ht).falls h₁.ge he).not_ge hh).elim

theorem outer_survives (h₅ : Focused.strength h.chart<5) : Cross h.chart h.src s.r := by
  classical
  rcases s.high with he|he
  swap; exact he
  have hm := middle_zero s hp ht h₁
  have hl : s.l=0 := le_antisymm (s.lc.trans_eq hm)
    (s.low.elim (fun h => h.1.ge) (fun h => h.ray.pos.le))
  have hf := h.focused_of_trace ht
  have hv := (wide_vertex h.range h.zero h.upper ht).1
  have h₂ : 0<Hopf.second (model h.chart) h.src := by
    rw [hv]
    exact hf.second (hv ▸ h₁) h₅
  have htr : tr (model h.chart) h.src=0 := (trace _ _).symm.trans ht
  obtain ⟨R,hR,hh⟩ := Hopf.quintic_bound h.origin_zero htr h.origin_det h₁ h₂.ne'
  have a := contracts' htr hR (hl ▸ s.ll) (fun n => (h.nests n).low)
  have b := contracts' htr hR (hm ▸ s.cc) (fun n => (h.nests n).mid)
  have c := contracts' htr hR (he.1 ▸ s.rr) (fun n => (h.nests n).high)
  obtain ⟨n,hh,ha,hb,hc⟩ := ((h.lands.eventually hh).and (a.and (b.and c))).exists
  let z := h.nests n
  let X := Set.range z.low.L.z
  let Y := Set.range z.mid.L.z
  let Z := Set.range z.high.L.z
  have hxy : X≠Y := Last.separated _ _ z.lc.ne
  have hyz : Y≠Z := Last.separated _ _ z.cr.ne
  have hxz : X≠Z := Last.separated _ _ (z.lc.trans z.cr).ne
  have hb' : ({X,Y,Z} : Set FourCycles.Orbit).encard=3 := by
    rw [encard_insert_of_notMem (by simp [hxy,hxz]),encard_pair hyz]
    norm_num
  have hs : {X,Y,Z}⊆Hopf.small (h.arrival n).1 (h.a n) R := by
    exact insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
  have hzero : vel (h.arrival n).1 (h.arrival n).2=0 := (evalu _ _).symm.trans z.low.zero
  have hh := (encard_mono hs).trans (hh hzero)
  rw [hb'] at hh
  norm_num at hh

end Chambers.Ascend.WideLast
