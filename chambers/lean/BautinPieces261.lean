import BautinRuns261
import BautinBack261
import BautinLane261

/-! Eight path-connected pieces of the actual third-order
locus after deleting exterior saddle chains. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Bautin
open Chambers.Affine
open BautinBands (Row T)
variable {z : Mark}

theorem transfer (hz : z∈Weak) : (circuit z.1 ↔ circuit (F (data z).1)) ∧
    (neutral z.1 → neutral (F (data z).1)) := by
  obtain ⟨hd,he⟩ := data_chart hz
  generalize data z = y at hd he ⊢
  rcases y with ⟨a,x,r,k,w,p⟩
  rw [←he]
  obtain ⟨ha,hx,_,hk,hw,_⟩ := hd
  change x ≠ 0 at hx
  change k < 0 at hk
  change 0 < w at hw
  have hs := build_spec (p:=p) (r:=r) (w:=w) (C:=mode a x) hk.ne
  have hm := normal_push a hx hw.ne'
  refine ⟨⟨fun h => ?_,fun h => ?_⟩,fun h => ?_⟩
  · have hh := hm.orbital.carry_circuit (hs.inverse.orbital.carry_circuit h)
    simpa [hw.ne'] using scale_circuit (inv_pos.mpr hw) hh
  · exact hs.orbital.carry_circuit (hm.inverse.orbital.carry_circuit (scale_circuit hw h))
  have hh := hm.orbital.carry_neutral (hs.inverse.orbital.carry_neutral h)
  simpa [hw.ne'] using scale_neutral (inv_pos.mpr hw) hh

def Cleared : Set Mark := {z | z∈Weak ∧ ¬circuit z.1}

theorem weak_nonneutral (hz : z∈Weak) : ¬neutral z.1 := by
  let a := (data z).1
  have ha : a∈BautinBands.canonical := (data_chart hz).1.1
  rcases mul_pos_iff.mp ha.1 with hh|hh
  · exact fun ⟨s,t,h,_⟩ => blank hz hh.2 _ h.projects
  obtain ⟨q,c,h,he⟩ := extract hh.1 hh.2
  intro hn
  have hf : neutral (F a) := (transfer hz).2 hn
  rw [←he] at hf
  exact h.nonneutral hf

theorem simple (hz : z∈Cleared) : Hopf.SimpleMark z.1 z.2 := by
  have h := hz.1
  have hg := h.2.2.2.2.2.2.2
  exact ⟨h.1,h.2.2.1,h.2.1,hg.2,hg.1,hz.2,weak_nonneutral h,fun p hp _ ht => weak_only h p hp ht⟩

theorem local_lane (hz : z∈Cleared) : PathGerm Lane z := lane_germ hz.1 (simple hz)

namespace Rail
variable (i : Rail)

def lifted := chart '' domain i.patch

theorem lifts : IsPathConnected i.lifted := by
  have ha := i.connected
  have hx : IsPathConnected {x : Plane | x ≠ 0} := ⟨(1,0),by simp,fun _ h => Affine.join_plane h⟩
  have hr : IsPathConnected (univ : Set ℝ) := isPathConnected_univ
  have hk : IsPathConnected (Iio (0:ℝ)) := (convex_Iio (0:ℝ)).isPathConnected ⟨-1,by norm_num⟩
  have hw : IsPathConnected (Ioi (0:ℝ)) := (convex_Ioi (0:ℝ)).isPathConnected ⟨1,by norm_num⟩
  have hp : IsPathConnected (univ : Set Plane) := isPathConnected_univ
  have hd : IsPathConnected (domain (i.patch)) := ha.prod (hx.prod (hr.prod (hk.prod (hw.prod hp))))
  exact hd.image' domain_cont


theorem inside : i.lifted ⊆ Cleared := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨_,ha,hc⟩ := i.regular hx.1
  obtain ⟨hz,he⟩ := chart_data (show x∈domain BautinBands.canonical from ⟨ha,hx.2⟩)
  refine ⟨hz,fun h => hc ?_⟩
  simpa [he] using (transfer hz).1.mp h
end Rail

instance : DecidablePred Positive := fun i => inferInstanceAs (Decidable (i≠Row.one ∧ i≠Row.two))

abbrev Piece := {i : Row // Positive i} ⊕ Rail

def cap : Piece → Set Mark
  | .inl i => region i
  | .inr j => j.lifted

theorem card_piece : Fintype.card Piece=8 := by
  rw [Fintype.card_sum]
  decide

theorem cap_path (i : Piece) : IsPathConnected (cap i) := by
  rcases i with i|j
  · exact connected i
  exact j.lifts

theorem cap_inside (i : Piece) : cap i⊆Cleared := by
  rcases i with i|j
  · exact fun _ hz => ⟨((region_iff _ _).mp hz).1,(i.property.clean hz).nocircuit⟩
  exact j.inside

theorem covered (hz : z∈Cleared) : ∃ i, z∈cap i := by
  let a := (data z).1
  obtain ⟨hd,he⟩ := data_chart hz.1
  have ha : a∈BautinBands.canonical := hd.1
  rcases mul_pos_iff.mp ha.1 with hh|hh
  · let i := lab ⟨z,hz.1⟩
    have hv : z∈region i := (belongs ⟨z,hz.1⟩ i).mpr rfl
    have ht : T a.1 a.2∈BautinBands.base i := ((region_iff _ _).mp hv).2.2.1
    have hg : Positive i := by
      constructor <;> intro hl <;> rw [hl] at ht <;> exact hh.2.not_gt ht.2
    exact ⟨.inl ⟨i,hg⟩,hv⟩
  obtain ⟨j,hj⟩ := Rail.all_patches ha hh.2 (mt (transfer hz.1).1.mpr hz.2)
  exact ⟨.inr j,_,⟨hj,hd.2⟩,he⟩
end Chambers.Bautin
