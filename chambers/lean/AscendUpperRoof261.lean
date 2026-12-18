import AscendWideObstacle261

/-! A saddle network with all its vertices in the upper
half-disk forces a mixed connection on that side. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky
open FourCycles (Params)
variable {p : Params}

def roofHalf : Set Space := {x | 0≤x.1.2}
theorem closed_roof : IsClosed roofHalf := isClosed_le continuous_const continuous_fst.snd
theorem upper_lift {G : FourCycles.Orbit} (hg : G⊆FourCycles.upperHalfPlane) :
    Lift.up '' G⊆roofHalf := by
  rintro _ ⟨x,hx,rfl⟩
  have hh : 0<(affine (Lift.up x)).2 := by rw [Lift.affine_up];exact hg hx
  exact ((div_pos_iff_of_pos_right (Wheel.up_pos _)).mp hh).le

theorem Upper.roof_flight (h : Upper p) (hn : ∃ N : Network (model p), N.knots⊆roofHalf) :
    Nonempty (Flight p) := by
  obtain ⟨N,hN⟩ := hn
  by_contra he
  have all (a : Space) (ha : a∈N.knots) : a=east := by
    have ht : 0≤a.1.2 := hN ha
    have hs := N.isSaddle ha
    have hw := h.clean a hs ht
    rcases ht.eq_or_lt with hy|hy
    · rcases yaxis a hs.1 hw hy.symm with hv|hv
      · exact (he (h.flight (hv ▸ ha))).elim
      exact hv
    exact (he (h.flight (h.west_of_north ha ⟨hw,hy,hs⟩))).elim
  obtain ⟨a,ha⟩ := N.inhabit
  obtain ⟨b,z,e⟩ := N.leaves ha
  have ha' := all a ha
  have hb' := all b e.right
  subst a; subst b
  rcases N.height.dichotomy e with hz|hz
  · exact Equator.cannot_return e.toArc hz
  have hr := Network.pole_radial e rfl rfl (fun t => (e.orbit.mem t).2.lt_of_ne' (hz t))
  exact hr.1.not_gt hr.2

end Chambers.Bautin.Sky
