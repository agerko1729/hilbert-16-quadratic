import WheelNest261
import Sky261
import WheelBox261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine Lift
variable {f : Coeff} {K : Set Plane} {p : Plane} {N : Network f}

def Separate (f : Coeff) (K : Set Plane) :=
  ∀ G, (field f).PeriodicOrbit G → Disjoint K G

theorem support_separate (hi : N.Interior) : Separate f (affine '' N.support) := by
  intro G hG
  obtain ⟨z,T,hz,he⟩ := Lift.of_periodic hG
  have hc : IsClosed (range z) := by
    rw [he]
    exact ((FourCycles.Rotation.compact_orbit hG).image continuous_up).isClosed
  apply Set.disjoint_left.mpr
  rintro _ ⟨q,hq,rfl⟩ hh
  have ht : q ∈ range z := by
    rw [he]
    exact ⟨_,hh,up_affine (N.disk_mem hq) (hi _ hq)⟩
  have H {q} (hq : q ∈ N.knots) (hp : q ∈ range z) : False := by
    obtain ⟨t,rfl⟩ := hp
    exact hz.toTrajectory.affine_moving (hz.interior t).ne' ((N.chart hi).knot _ hq).1
  rcases hq with hq|⟨a,b,y,hy,r,rfl⟩
  · exact H hq ht
  obtain ⟨s,hs⟩ := ht
  have hu := (hz.toTrajectory.shift s).unique (s:=0) (hy.orbit.shift r) (by simpa using hs)
  apply H hy.right (hc.mem_of_tendsto hy.stop ?_)
  refine Eventually.of_forall fun u => ⟨u-r+s,?_⟩
  simpa using congrFun hu (u-r)

theorem confined_passage (hi : N.Interior) {a b : Space}
    (h : Relation.TransGen (graphOn f N.knots) a b) :
    ∃ K ⊆ affine '' N.support, Passage f (affine a) (affine b) K := by
  have hc {a b : Space} (he : graphOn f N.knots a b) :
      ∃ K ⊆ affine '' N.support, Passage f (affine a) (affine b) K := by
    obtain ⟨z,hz⟩ := N.witness he
    refine ⟨_,?_,arc_passage hi hz⟩
    rintro _ (rfl|rfl|⟨t,rfl⟩)
    · exact ⟨_,N.knot_mem hz.left,rfl⟩
    · exact ⟨_,N.knot_mem hz.right,rfl⟩
    exact ⟨_,N.track_mem hz t,rfl⟩
  induction h with
  | single h => exact hc h
  | tail _ he ih =>
    obtain ⟨K,hK,h⟩ := ih
    obtain ⟨H,hH,h'⟩ := hc he
    exact ⟨_,union_subset hK hH,h.thenPassage h'⟩

theorem confined_carrier (hi : N.Interior) {q : Space} (hq : q ∈ N.support) :
    ∃ K, Carrier f K ∧ affine q ∈ K ∧ Separate f K := by
  have hn (K) (hK : K ⊆ affine '' N.support) : Separate f K :=
    fun G hG => (support_separate hi G hG).mono_left hK
  rcases hq with hq|⟨a,b,z,hz,t,rfl⟩
  · obtain ⟨K,hK,h⟩ := confined_passage hi (N.go q hq q hq)
    exact ⟨K,⟨h.size,h.knots,h.arc,h.returns⟩,h.left,hn K hK⟩
  obtain ⟨S,hS,hP⟩ := confined_passage hi (N.go _ hz.right _ hz.left)
  have h := (arc_passage hi hz).thenPassage hP
  refine ⟨_,⟨h.size,h.knots,h.arc,h.returns⟩,.inl (.inr (.inr ⟨t,rfl⟩)),hn _ (union_subset ?_ hS)⟩
  rintro _ (rfl|rfl|⟨u,rfl⟩)
  · exact ⟨_,N.knot_mem hz.left,rfl⟩
  · exact ⟨_,N.knot_mem hz.right,rfl⟩
  exact ⟨_,N.track_mem hz u,rfl⟩

theorem anchored_network {N : Network f} (hi : N.Interior) (hf : SimpleZeros f)
    (hb : ¬badInfinity f) (hp : vel f p = 0) (hd : 0 < det f p) :
    ∃ p K, vel f p = 0 ∧ Node.Focus (jac f p) ∧ Anchored f p K ∧ Separate f K := by
  have C := N.chart hi
  by_contra hn
  have hc : N.Cuts f affine := by
    intro a ha hs
    have hpos : 0 < det f a := lt_of_le_of_ne hs fun he => hf _ ha he.symm
    by_cases hfocus : Node.Focus (jac f a)
    · obtain ⟨v,hv,hv'⟩ := has_root f
      refine ⟨v,C.strict_line a v ?_⟩
      intro q hq he
      obtain ⟨K,hK,hm,hs⟩ := confined_carrier hi hq
      exact (hn ⟨a,K,ha,hfocus,⟨hK,_,hm,line_ang hv hv' he⟩,hs⟩).elim
    rw [Node.Focus,trace_jac,determinant_jac,not_lt] at hfocus
    have ht : tr f a ≠ 0 := by intro e; rw [e] at hfocus; linarith
    have hv : Collar.Permitted f a := hfocus.lt_or_eq.imp_right (Collar.repeated hb hpos)
    rcases hv.dichotomy hpos ht with ⟨v,hv,hr,hh⟩|⟨v,hv⟩
    · refine ⟨v,C.invariant_line ha hpos hv ?_⟩
      intro t
      rw [Collar.sweep ha,hr,hh,mul_zero,mul_zero,add_zero]
    exact ⟨v,C.strict_line a v fun _ hq he => hv.cross ha hpos (C.outer ha hpos hq) he⟩
  exact hc.impossible C hp hd

end Chambers.Wheel

