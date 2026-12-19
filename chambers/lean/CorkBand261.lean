import CorkSink261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon
theorem flip_rotor (hr:Rotor f):Rotor (reverse f):=by
  refine ⟨(Hold.reverse_base _).mpr hr.base,?_⟩
  intro p hp
  have he:initial (reverse f) p=initial f (flipY p):=by simp [initial,reverse,reflect,jac,wedge,act,flipY];ring
  rw [he];exact hr.rot _ (fun e=>hp (by rw [←flipY_twice p,e,flipY_zero]))
theorem flip_simple (hr:SimpleZeros f):SimpleZeros (reverse f):=by
  intro p hz
  rw [←flipY_twice p] at hz ⊢
  rw [Hold.reverse_area];exact hr _ ((Hold.reverse_zero _ _).mp hz)
theorem flip_det (f:Coeff):det (reverse f) 0=det f 0:=by simpa only [flipY_zero] using Hold.reverse_area f 0
end Lagoon
namespace Laguna.Top
open Node.Elliptic (Trap)
open Lagoon (Port Uniform)
open Fence.Crowd (Only)
variable (h:Top f)
include h
theorem paired (he:vel f 0=0) (hb:0<beta f) (ho:Tests.Present (field f) 0):Only f 0:=by
  have ha:Tests.Present (project f).field (Chart.offset f):=by
    rw [←h.toFace.spec]
    simpa only [act_zero,zero_add] using present_push h.toFace.pushes ho
  obtain ⟨w⟩:=h.positive.pos_roots h.B
  rw [beta,back_data h.B w] at hb
  have hp:=h.positive.indefinite w
  have hv:=Tests.present_match (w.params.saddleRange_of_cases (.inl hp))
    (w.change.equilibrium (h.upper he).1) (Tests.Roots.mot w h.height) (ha.map w.change (Tests.Roots.scalar w _))
  exact h.inside he fun _ he hy hj=>hb.not_ge (Tests.residues hp hv (bottom h.positive w he hy hj)).1
theorem maintained (hb:0<beta f) (ho:∀ᶠ g in 𝓝 f,vel g 0=0→Tests.Present (field g) 0):Uniform f:=by
  obtain ⟨B,H,hH,hk⟩:=Bridge.align (show Pushes Id2 0 f f by simpa only [change_id] using change_spec Id2 0 f id_pos.ne') id_pos h.level h.toFace.sector.infty.1
  filter_upwards [hk,hH.eventually h.nearby,hH.eventually ho,hH.eventually (h.continuity.1.eventually_const_lt hb)] with k hk hh ho hb he
  have hh:=hh hk.2.2
  have ha:=hk.2.1.forward 0
  simp only [act_zero,zero_add,he] at ha
  apply Only.pull hk.2.1
  simpa only [act_zero,zero_add] using hh.paired ha hb (ho ha)
theorem down (hr:Rotor f) (hs:SimpleZeros f) (ht:tr f 0≤0) (hb:0<beta f) (hp:tr f 0<0→Trap (reverse f)):Port f:=by
  have hi:=h.toFace.sector.infty
  have hd:0<det f 0:=by linarith only [sq_nonneg (tr f 0),h.focus]
  refine ⟨hr,hd,hs,hi.1,hi.2.2,?_⟩
  rcases ht.eq_or_lt with ht|ht
  · exact h.uniform_margin hb (h.weak hr.base ht).1
  apply h.maintained hb
  have hv:¬badInfinity (reverse f):=reverse_infty (by rw [reverse_twice];exact hi.1)
  have hh:0<det (reverse f) 0:=by rwa [Lagoon.flip_det]
  have ha:=(hp ht).birth (Lagoon.flip_rotor hr) (leading_of_good_infinity hv) (Lagoon.flip_simple hs) hh
  have hc:Continuous (fun g:Coeff=>tr g 0):=by unfold tr;fun_prop
  filter_upwards [(reverse_cont.tendsto f).eventually ha,hc.continuousAt.eventually_lt_const ht] with g ha ht hz
  have he:reverse g∈Hopf.plus:=⟨(Hold.reverse_base _).mpr hz,by rw [reverse_tr];exact neg_pos.mpr ht⟩
  obtain ⟨G,hG,hs⟩:=(ha he).self_of_nhds he.1
  have hj:=Hold.flip_orbit hG hs
  rw [reverse_twice,flipY_zero] at hj;exact .inr ⟨_,hj⟩
end Laguna.Top
end Chambers.Sct.Inlet
