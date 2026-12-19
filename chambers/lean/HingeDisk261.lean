import HingeMarch261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
open Wheel (Guard RegularRim inner rim)
open Wheel.Wash (peg circle recenter)
open FourCycles Confinement One.Stable
variable {K G:Set Plane}
theorem edge_all (h:Guard f K) (hg:(field f).PeriodicOrbit K):K⊆rim K:=by
  obtain ⟨z,T,hz,hG⟩:=Lift.of_periodic hg
  obtain ⟨_,_,ha⟩:=h.point (show (1,0)≠(0:Plane) by simp)
  obtain ⟨s,hs⟩:= (Wheel.lift_eq hG).symm.subset ha.1
  simp only [Function.comp_apply] at hs
  have hj:=h.rim_invariant hz.toTrajectory (hz.interior s) (hs.symm ▸ ha)
  intro w hw
  obtain ⟨t,rfl⟩:=(Wheel.lift_eq hG).symm.subset hw
  exact hj t
theorem disk_trap (h:Guard f K) (hg:(field f).PeriodicOrbit K):(field f).Traps (closure (inner K)):=by
  have ha:=edge_all h hg
  obtain ⟨z,hz,hl,⟨T,hT,ht⟩,rfl⟩:=hg
  let L:Loop (field f):=⟨z,hz,hl,T,hT,ht⟩
  intro w a b hw ha' t htt
  rcases h.closure_cases ha' with hi|hr
  · let P:=inner (range z)
    have hop:IsOpen P:=Wheel.inner_open h.finiteSize.isClosed
    have hc:ContinuousOn w (Icc a b):=fun s hs=>(hw s hs).continuousAt.continuousWithinAt
    have he:w '' Icc a b⊆P ∪ (closure P)ᶜ:=by
      rintro _ ⟨s,hs,rfl⟩
      by_cases he:w s∈closure P
      · left;rcases h.closure_cases he with he|he
        · exact he
        exact (Wheel.inner_ne hi ((L.arc_iff hw hs).mp he.1)).elim
      exact .inr he
    have hu:Disjoint P (closure P)ᶜ:=Set.disjoint_left.mpr (fun _ hk hj=>hj (subset_closure hk))
    have ht: (w '' Icc a b ∩ P).Nonempty:=⟨_,mem_image_of_mem _ ⟨le_rfl,htt.1.trans htt.2⟩,hi⟩
    exact subset_closure (((isPreconnected_Icc.image w hc).subset_left_of_subset_union hop
      isClosed_closure.isOpen_compl hu he ht) (mem_image_of_mem _ htt))
  exact Guard.rim_closure (ha ((L.arc_iff hw htt).mpr hr.1))
theorem disk_spin (h:Guard f K) (hg:(field f).PeriodicOrbit K) (hv:v∈closure (inner K))
    (hn:v≠0):0<Wheel.spin f v:=by
  rcases h.closure_cases hv with h₁|h₁
  · exact h.positive h₁ hn
  exact (h.moving h₁).resolve_right (RegularRim.of_orbit hg _ h₁)
theorem shifted (hg:(field f).PeriodicOrbit K):(field (recenter f m)).PeriodicOrbit (circle m K):=by
  have ht:Pushes Id2 (-m) f (recenter f m):=Wheel.Wash.shift
  have he:ht.conjugacy.map '' K=circle m K:=by
    unfold circle;congr 1;funext z;change act Id2 z+ -m=z-m;rw [act_id,sub_eq_add_neg]
  rw [←he];exact ht.conjugacy.periodic hg
theorem guard (h:m∈(field f).good) (hv:0<(jac f m).1.2)
    (hg:(field f).PeriodicOrbit G) (hs:Surrounds G m):Guard (recenter f m) (circle m G):=by
  have he:Pushes Id2 (-m) f (recenter f m):=Wheel.Wash.shift
  rw [he.unique (change_spec _ _ _ he.nonsingular)]
  simpa only [Wheel.Wash.moved,act_id] using Wheel.Wash.guard h hv hg hs

end Chambers.Hinge
