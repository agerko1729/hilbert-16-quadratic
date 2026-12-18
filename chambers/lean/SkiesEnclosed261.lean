import SkiesReverse261

/-! Every periodic image in a mixed sector lies strictly inside
the sweep of a saddle network whose knots are all at infinity. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies
open Chambers.Affine Wheel Lift
variable {f g : Coeff} {p q : Plane} {K G : Set Plane} {N : Network f}

theorem support_far {x : Space} (hx : x∈N.support) (hw : 0<x.2)
    (hG : (field f).PeriodicOrbit G) : affine x∉G := by
  intro hh
  obtain ⟨z,T,hz,he⟩ := Lift.of_periodic hG
  have hc : IsClosed (range z) := by
    rw [he]
    exact ((FourCycles.Rotation.compact_orbit hG).image continuous_up).isClosed
  have ht : x ∈ range z := by
    rw [he]
    exact ⟨_,hh,up_affine (N.disk_mem hx) hw⟩
  have H {q} (hq : q ∈ N.knots) (hp : q ∈ range z) : False := by
    obtain ⟨t,rfl⟩ := hp
    exact hz.moving t (N.isSaddle hq).2.1
  rcases hx with hq|⟨a,b,y,hy,r,rfl⟩
  · exact H hq ht
  obtain ⟨s,hs⟩ := ht
  have hu := (hz.toTrajectory.shift s).unique (s:=0) (hy.orbit.shift r) (by simpa using hs)
  apply H hy.right (hc.mem_of_tendsto hy.stop ?_)
  refine Eventually.of_forall fun u => ⟨u-r+s,?_⟩
  simpa using congrFun hu (u-r)

theorem away_translated (hG : (field (translated f p)).PeriodicOrbit G)
    {x : Space} (hx : x∈N.support) (hw : 0<x.2) : affine x-p∉G := by
  intro hh
  let a := (push f p).conjugacy
  have ht : a.map (affine x) ∈ G := by
    change act Id2 (affine x)+ -p∈G
    rwa [act_id,←sub_eq_add_neg]
  exact support_far hx hw (a.symm.periodic hG) ⟨_,ht,a.map.symm_apply_apply _⟩

theorem outside_period (hn : ∀ x∈N.knots, x.2=0)
    (hG : (field (translated f p)).PeriodicOrbit G) (hr : Guard (translated f p) G)
    {x : Space} (hx : x∈N.support) (hw : 0<x.2) : affine x-p∉inner G := by
  intro hi
  rcases hx with hx|⟨a,b,z,e,t,rfl⟩
  · exact hw.ne' (hn _ hx)
  let u := fun t => affine (z t)-p
  have hc : Continuous u := (affine_cont e.orbit hw).sub continuous_const
  have hu : range u ⊆ inner G := by
    apply IsPreconnected.subset_left_of_subset_union (inner_open hr.finiteSize.isClosed)
      isClosed_closure.isOpen_compl (Set.disjoint_left.mpr (fun _ hx he => he (subset_closure hx)))
      _ ⟨_,mem_range_self t,hi⟩
    · exact isPreconnected_range hc
    rintro _ ⟨s,rfl⟩
    by_cases hx : u s ∈ closure (inner G)
    · exact .inl ((hr.closure_cases hx).resolve_right fun hj =>
        away_translated hG (N.track_mem e s) (e.orbit.height_pos hw s) hj.1)
    exact .inr hx
  let A := fun x : Plane => up (x+p)
  have hA : Continuous A := continuous_up.comp (continuous_id.add continuous_const)
  have he : b ∈ A '' closure (inner G) := (hr.compact_inner.image hA).isClosed.mem_of_tendsto e.stop
    (Eventually.of_forall fun s => ⟨u s,subset_closure (hu (mem_range_self _)),by
      unfold A u; rw [sub_add_cancel]; exact up_affine (e.orbit.mem s) (e.orbit.height_pos hw s)⟩)
  obtain ⟨v,_,rfl⟩ := he
  exact (up_pos _).ne' (hn _ e.right)

theorem witness (h : Framed (translated f p) K (extFrame Id2 (-p) '' N.support)) (hq : q∈K) :
    ∃ x∈N.support, 0<x.2 ∧ affine x-p=q := by
  obtain ⟨_,⟨x,hx,rfl⟩,hw,he⟩ := h.witness _ hq
  have hh : 0<x.2 := hw
  rw [Rail.projected_frame x hh.ne'] at he
  exact ⟨x,hx,hh,by simpa [Wheel.place,act_id,sub_eq_add_neg] using he⟩

theorem enclosed (h : Framed (translated f p) K (extFrame Id2 (-p) '' N.support))
    (hn : ∀ x∈N.knots, x.2=0) (hd : 0<det (translated f p) 0)
    (hG : (field (translated f p)).PeriodicOrbit G) (hm : FourCycles.Surrounds G 0) :
    G ⊆ inner K := by
  have hr := periodic_guard h.toRotor hd hG hm
  have ha (q : Plane) (hq : q∈K) : q∉G ∧ q∉inner G := by
    obtain ⟨x,hx,hw,rfl⟩ := witness h hq
    exact ⟨away_translated hG hx hw,outside_period hn hG hr hx hw⟩
  obtain ⟨t,ht,hq⟩ := hr.point (show ((1,0):Plane) ≠ 0 by simp)
  have hv : t • ((1,0):Plane) ∈ inner K := by
    intro s hs hk
    rcases hs.2.eq_or_lt with rfl|hs'
    · rw [one_smul] at hk
      exact (ha _ hk).1 hq.1
    exact (ha _ hk).2 (rim_inner hq ⟨hs.1,hs'⟩)
  apply IsPreconnected.subset_left_of_subset_union (inner_open h.closed) isClosed_closure.isOpen_compl
    (Set.disjoint_left.mpr (fun _ hx he => he (subset_closure hx))) _ ⟨_,hq.1,hv⟩
  · obtain ⟨z,T,hz,he⟩ := Lift.of_periodic hG
    rw [←lift_eq he]
    exact isPreconnected_range (affine_cont hz.toTrajectory (hz.interior 0))
  intro x hx
  by_cases hu : x∈closure (inner K)
  · exact .inl ((h.toSweep.closure_cases hu).resolve_right fun he => (ha x he.1).1 hx)
  exact .inr hu

end Chambers.Skies
