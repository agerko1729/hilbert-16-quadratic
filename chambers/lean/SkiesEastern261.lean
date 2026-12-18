import SkiesSliver261

/-! Connection across the repeated eigenvalue of the limiting
node requires no comparison at the degenerate equator. -/
open Set
noncomputable section
namespace Chambers.Skies
open Chambers.Affine
variable {x y : Family} {i : Bool×Bool} {w : Trine.Data}

theorem Reached.no_left (h : Reached x i w w.r) : ¬w.Left := by
  intro hv
  have hn := trace_ne_zero h.regular _ h.roots.marked.1.1 h.roots.marked.1.2
  obtain ⟨G,hG,hm⟩ := hv.resolve_left (by rw [field_trace];exact hn)
  exact h.roots.pr (unique_of_equal h.one ⟨G,(h.roots.signed_west.member
    ((field_eval _ _).trans h.roots.zn.1) hG hm).1⟩)

theorem Reached.no_right (h : Reached x i w w.p) : ¬w.Right := by
  intro hv
  have hn := trace_ne_zero h.regular _ h.roots.marked.2.2.1 h.roots.marked.2.2.2
  obtain ⟨G,hG,hm⟩ := hv.resolve_left (by rw [field_trace];exact hn)
  exact h.roots.pr (unique_of_equal h.one ⟨G,(h.roots.signed_east.member
    ((field_eval _ _).trans h.roots.zn.2.2) hG hm).1⟩).symm

theorem East.mixed (h : East x false) (g : East y false) :
    ConnectedComponents.mk x=ConnectedComponents.mk y := by
  obtain ⟨i,w,h,he⟩ := h
  obtain ⟨j,z,g,hr⟩ := g
  exact h.link g (h.roots.end_join g.roots h.regular g.regular
    (Binest.occ_present h.occ) h.no_left he (Binest.occ_present g.occ) g.no_left hr)

end Chambers.Skies