import SkiesRetainTip261

/-! Full connection in the mixed western chamber. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Trine.Data.Roots
open Chambers.Skies
variable {w z : Data} (h : w.Roots)
include h
theorem reaches_roof (hw : w.f∈U) (ha : w.Left) (hn : ¬w.Right) (hd : 0<w.U₂ w.v) :
    ∃u,u.EndWest ∧ w.DualPath u := by
  have hv : tr w.f w.p≠0 := trace_ne_zero hw _ h.marked.1.1 h.marked.1.2
  obtain ⟨S,hS,hh⟩ := ha.resolve_left (by rw [field_trace];exact hv)
  have hc : Binest.Circle w.f w.p S := ⟨hS,hh,h.zn.1⟩
  obtain ⟨T,hT,h₁⟩ := (Trim.tip h ha).choose
  obtain ⟨δ,hδ,he⟩ := Trim.uniformR h ha T
  have hm : ∀ᶠ i in 𝓝[>] (0:ℝ), i∈Ioo 0 (min 1 w.C) :=
    eventually_mem_nhdsWithin.and ((eventually_lt_nhds (lt_min zero_lt_one h.hC)).filter_mono nhdsWithin_le_nhds)
  have hG := (Trim.near_tip h ha hT h₁).and ((Trim.uniformW h hc T).and he)
  obtain ⟨i,hi,hb,hW,hE⟩ := (hm.and (hG.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨hr,hr'⟩ := Trim.mid_ok h hi
  let v := Trim.data w i
  have hR : v.Roots := hr.roots _
  have hL : v.Left := hr.west_progress ha
  have hP : 0<v.excess := add_pos (hR.left_needs hL).1 (mul_pos hR.posB hR.hC)
  have hN : Room v T δ := ⟨hT,hδ,hb.1,hW hr,hE hr⟩
  have hh := hN.link hR hL (hr.inactive hr' hd ha hn) (hr.rateE (hr.drop_pos ha) (min_le_left _ _) hd)
  have hB : (v.bent T).Roots := hR.blast_root hb.1 le_rfl
  obtain ⟨a,h₁,h₂⟩ := hB.to_west hb.2 (hR.blast_west hT hb.1 hP (hW hr T ⟨hT.le,le_rfl⟩))
  exact ⟨a,h₁,((hr.link hr' hd ha hn hw).trans hh).trans h₂⟩

theorem roof_join (g : z.Roots) (hw : w.f∈U) (hz : z.f∈U)
    (hl : w.Left) (hr : ¬w.Right) (hd : 0<w.U₂ w.v)
    (gl : z.Left) (gr : ¬z.Right) (gd : 0<z.U₂ z.v) : JoinedIn U w.f z.f := by
  obtain ⟨a,ha,hw'⟩ := h.reaches_roof hw hl hr hd
  obtain ⟨b,hb,hz'⟩ := g.reaches_roof hz gl gr gd
  exact TraceWall.joins ((hw'.trans (ha.join hb)).trans hz'.symm) hw hz
end Chambers.Trine.Data.Roots

namespace Chambers.Skies
open Chambers.Affine
variable {x y : Family}
theorem West.mixed (h : West x false) (g : West y false) :
    ConnectedComponents.mk x=ConnectedComponents.mk y := by
  obtain ⟨i,w,h,he⟩ := h
  obtain ⟨j,z,g,hr⟩ := g
  exact h.link g (h.roots.roof_join g.roots h.regular g.regular
    (Binest.occ_present h.occ) h.no_right he (Binest.occ_present g.occ) g.no_right hr)
theorem one_connected (h : profile x=(3,1,1,2)) (g : profile y=(3,1,1,2)) :
    ConnectedComponents.mk x=ConnectedComponents.mk y :=
  (one_source h).mixed (one_source g)
end Chambers.Skies