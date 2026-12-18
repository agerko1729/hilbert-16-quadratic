import FenceMirror261
import FenceWest261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Fence
open Chambers.Affine
open Chambers.Single (X Y west east)
variable {r : Data} {z : ℝ → Space} {u : Space}

theorem zero_axis (r : Data) (h : u ∈ disk) (hy : u.1.2 = 0) (hw : u.2 = 0) :
    compact r.p.make u = 0 := by
  have ht := h.1
  rw [hy,hw] at ht
  have he : u.1.1^2 = 1 := by linarith only [ht]
  ext <;> simp [compact,radial,hom,Offset.Raw.make,hy,hw,he]
  linear_combination -r.p.q*he

theorem west_block (hr : r.Ready) (hz : Trajectory r.p.make z)
    (ha : Tendsto z atBot (𝓝 west)) (hb : Tendsto z atTop (𝓝 u)) : 0 < u.2 := by
  by_cases he : ∃ t, 0 < (z t).2
  · obtain ⟨t,ht⟩ := he
    exact hr.view.west_finite hz (hz.height_pos ht) ha hb
  push Not at he
  have hw (t) : (z t).2 = 0 := le_antisymm (he _) (hz.mem _).2
  let V := fun v : Space => v.1.2
  let L := fun v : Space => v.1.1-radial r.p.make v
  have hd (t) : HasDerivAt (V ∘ z) (L (z t)*V (z t)) t := by
    apply (hz.Y t).congr_deriv
    simp [L,V,compact,hom,Offset.Raw.make,hw t]; ring
  have hc : Continuous L := by unfold L radial hom; fun_prop
  have hc' : Continuous V := by unfold V; fun_prop
  have hn (t) : V (z t) ≠ 0 := fun hh => hz.moving t (zero_axis _ (hz.mem t) hh (hw t))
  have hu := Barrier.goes_left hd ((hc'.tendsto west).comp ha) ((hc.tendsto west).comp ha) hn
  simp [L,west,radial,hom,Offset.Raw.make] at hu
  linarith [hr.hi]

theorem east_block (hr : r.Ready) (hz : Trajectory r.p.make z)
    (ha : Tendsto z atBot (𝓝 u)) (hb : Tendsto z atTop (𝓝 east)) : 0 < u.2 := by
  have h' := ((mirror_cont.tendsto _).comp hb).comp tendsto_neg_atBot_atTop
  have h'' := ((mirror_cont.tendsto _).comp ha).comp tendsto_neg_atTop_atBot
  have he : mirror east = west := by simp [mirror,east,west]
  rw [he] at h'
  exact west_block (u:=mirror u) hr.reverse (Data.motion hz) h' h''

end Chambers.Fence
