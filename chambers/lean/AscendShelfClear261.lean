import AscendShelfBounds261

/-! Simplicity and uniqueness above the damping
root even at the one-third index. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Shelf.Frame
open FourCycles Confinement
variable {p : Params} (h : Frame p) (ht : height p (base p)=0)
include h ht

theorem at_vertex : p.field.eval (vertex p)=0 := by
  have hv : p.xNull p.A= -p.t := by rw [p.xNull_eq];field_simp [h.side.pos.ne']
  rw [vertex,←hv,p.field_nullcline h.side.pos.ne',height_eq h.side.hp,ht];rfl

theorem restoring : slope p p.A<0 ∧ ∀ y,p.A<y → p.R y≠0 := by
  have w := h.side
  have hz : p.R p.A=0 := (height_eq w.hp).trans ht
  rcases le_total (1-p.q) (p.A*(1+p.q)) with he|he
  · obtain ⟨b,hb,_⟩ := pole_roots w ht h.beta
    have hv (y : ℝ) (hy : p.A≤y) :=
      curved hb w.theta.le (w.pos.trans_le hy).ne' (curve_right w.pos w.left w.right he hy)
    have ha := hv _ le_rfl
    rw [hz] at ha
    refine ⟨neg_of_mul_neg_right ha w.pos.le,fun y hy hh => ?_⟩
    have hm := decreasing (convex_Ici p.A) (fun _ hy => (w.pos.trans_le hy).ne') (fun _ hy => hv _ hy)
    have hs := hm (show p.A∈Ici p.A from by simp) hy.le hy
    simp [hz,hh] at hs
  have hv := w.weak he hz h.soft
  exact ⟨hv,fun y hy hh => hy.ne (w.unique he le_rfl hz hv.le hy.le hh (w.positive he hy hh hz.ge).le)⟩

theorem focused : Focused p := by
  obtain ⟨_,_,_,hh,_⟩ := axis_zero h.side (h.at_vertex ht)
  have hs := (h.restoring ht).1
  refine ⟨⟨h.side.hp,h.side.left,sub_pos.mpr h.side.right,pole_of h.side ht,h.side.theta,h.beta⟩,?_⟩
  rw [hh]
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos h.side.pos) hs

theorem clear : ChamberFlightGap.Clear true p (vertex p) := by
  intro a _ ha he
  obtain ⟨_,hv,hr,_⟩ := axis_zero h.side he
  have hz : a.2=p.A := le_antisymm (le_of_not_gt (fun hn => (h.restoring ht).2 _ hn hr)) ha
  obtain ⟨_,hw,_⟩ := axis_zero h.side (h.at_vertex ht)
  rw [hz] at hv
  exact Prod.ext (hv.trans hw.symm) hz

end Chambers.Ascend.Shelf.Frame