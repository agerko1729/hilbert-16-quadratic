import WheelLink261
import Clear261

/-! A closed trajectory or directed circuit about a unique
positive zero supplies a compact guard. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine

variable {f : Coeff} {z : ℝ → Space} {T : ℝ} {q v : Plane}

theorem line_ang (hv : v ≠ 0) (ha : ang f v = 0) (hq : wedge v q = 0) : ang f q = 0 := by
  obtain ⟨t,rfl⟩ := Equator.proportional hv hq
  rw [show ang f (t • v) = t^3 * ang f v by simp [ang,hom]; ring,ha,mul_zero]

theorem cycle_guard (h : ClosedOrbit f z T) (hr : Rotor f) (h₀ : Node.Source f 0) :
    ∃ K, Guard f K := by
  let x := affine ∘ z
  let K := range x
  have hx : Continuous x := continuous_iff_continuousAt.mpr
    (fun t => (h.toTrajectory.affine_rate (h.interior t).ne').continuousAt)
  have he : K = x '' Icc 0 T := by
    apply Subset.antisymm _ (image_subset_range _ _)
    rintro _ ⟨t,rfl⟩
    obtain ⟨s,hs,hs'⟩ := h.periodic.exists_mem_Ico h.pos t 0
    exact ⟨s,⟨hs.1,by linarith [hs.2]⟩,congrArg affine hs'.symm⟩
  have hc : IsCompact K := by rw [he]; exact isCompact_Icc.image hx
  have hn : (0:Plane) ∉ K := by
    rintro ⟨t,ht⟩
    exact h.toTrajectory.affine_moving (h.interior t).ne' (ht.symm ▸ hr.base)
  have hm : ∀ p ∈ K, vel f p ≠ 0 → localArc f K p := by
    rintro _ ⟨t,rfl⟩ _
    exact at_range h.toTrajectory h.interior t
  have hb : Returns f K := by
    rintro L _ _ hd ⟨⟨_,⟨t,rfl⟩,ht⟩,_,⟨s,rfl⟩,hs⟩
    obtain ⟨a,ha,he'⟩ := h.periodic.exists_mem_Ico h.pos t (s+1)
    have hu := hd z h.toTrajectory (h.interior 0) (fun a => mem_range_self a) s a
      (by linarith [ha.1]) hs
    rw [←he'] at hu
    exact ht.not_ge hu
  obtain ⟨p,hp,hd,hp',_⟩ := h.encloses
  have heq : p = 0 := by
    by_contra hh
    nlinarith only [hd,h₀.2.2.2 _ hp hh,sq_nonneg (tr f p)]
  subst p
  obtain ⟨v,hv,ha⟩ := has_root f
  obtain ⟨q,hq,hq'⟩ := Collar.meet hp' hv
  rw [sub_zero] at hq'
  exact ⟨K,of_returns hr hc hn hm hb (line_mark hr hq (fun he => hn (he ▸ hq)) (line_ang hv ha hq'))⟩

theorem links {N : Network f} (hi : N.Interior) (h₀ : Node.Source f 0) {a b : Space}
    (h : Relation.TransGen (graphOn f N.knots) a b) :
    ∃ K, Link f (affine a) (affine b) K := by
  induction h with
  | single h =>
    obtain ⟨_,hz⟩ := N.witness h
    exact ⟨_,arc_link hi h₀ hz⟩
  | tail _ he ih =>
    obtain ⟨K,hK⟩ := ih
    obtain ⟨_,hz⟩ := N.witness he
    exact ⟨_,hK.thenLink (arc_link hi h₀ hz)⟩

theorem hits {N : Network f} (hi : N.Interior) (h₀ : Node.Source f 0) (v : Plane) :
    ∃ q ∈ N.support, wedge v (affine q) = 0 := by
  by_contra! h
  have C := N.chart hi
  have hs : N.Sided (fun q => wedge v (affine q)) := by
    apply N.sided_of_up
    · intro p hp
      exact (wedge_cont v).continuousAt.comp (C.cont _ (N.knot_mem hp))
    · intro p hp; exact h _ (N.knot_mem hp)
    · intro a b z hz t; exact (line_d v (C.ode _ _ _ hz t)).differentiableAt
    · intro a b z hz t he; exact (h _ (N.track_mem hz t) he).elim
  have hc : N.Cuts f affine := by
    intro p hp hd
    have he : p = 0 := by by_contra hn; exact (h₀.2.2.2 p hp hn).not_ge hd
    exact ⟨v,by simpa only [he,sub_zero] using hs⟩
  exact hc.impossible C h₀.1 h₀.2.1

theorem circuit_guard (h : circuit f) (hr : Rotor f) (h₀ : Node.Source f 0)
    (hi : ¬badInfinity f) : ∃ K, Guard f K := by
  obtain ⟨N⟩ := network_of_circuit h
  have hl := h₀.tag ((infinity_regular_iff _).mp hi).1
  have hw := N.interior hi (by omega)
  obtain ⟨v,hv,ha⟩ := has_root f
  obtain ⟨q,hq,he⟩ := hits hw h₀ v
  have C := N.chart hw
  have hn : affine q ≠ 0 := C.avoids h₀.1 h₀.2.1.le hq
  have hr' := line_ang hv ha he
  rcases hq with hq|⟨a,b,z,hz,t,rfl⟩
  · have hp' : 0 < spin f (affine q) := by rw [hr.total,hr',add_zero]; exact hr.rot _ hn
    exact (spin_move hp' (C.knot _ hq).1).elim
  obtain ⟨S,hS⟩ := links hw h₀ (N.go _ hz.right _ hz.left)
  let K := insert (affine a) (insert (affine b) (range (affine ∘ z))) ∪ S
  have hK : Link f (affine a) (affine a) K := (arc_link hw h₀ hz).thenLink hS
  have ht : affine (z t) ∈ K := .inl (.inr (.inr ⟨t,rfl⟩))
  exact ⟨K,of_returns hr hK.size hK.outside hK.arc hK.returns (line_mark hr ht hn hr')⟩

end Chambers.Wheel
