import SkiesGustPace261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave.Tide
open Chambers.Affine Trine Wheel
variable {p C s h z u:ℝ} {x y:Box}
variable {e:Bool} {q:Plane} {P:ℝ→Space} {f:Coeff} {a:ℝ} {G K:Set Plane}
theorem stage (hc:0<C) (hx:Base p x) (hG:Orb p C x s G):
    ∃K,Guard (g p C x s) K ∧ (∀q∈rim K,vel (g p C x s) q≠0) ∧ ∀q∈closure (inner K),Ridge C x (b x) q:=by
  have hr:=fun q hq=>on_rails (q:=q) hc hx hG hq
  let w:=F p C x s
  have hh:=hx.ready hc s
  have hG:Binest.Circle w.f w.q G:=by rw [at_mark];exact hG
  have ht:Turns w:=by simpa only [Turns,Node.Focus,trace_jac,determinant_jac] using hG.focus
  let K:=place Id2 (-w.q) '' G
  have hk:=hG.push (move hh)
  rw [act_id,add_neg_cancel] at hk
  have hg:Guard (g p C x s) K:=periodic_guard (core_rotor hh ht) (hh.marked.2.1.2.trans_eq (track hh).2.symm) hk.orbit hk.around
  have he:∀q∈K,q+mark C∈G:=by
    rintro _ ⟨q,hq,rfl⟩
    rw [←at_mark p C x s]
    simpa [place,act_id,add_assoc,w] using hq
  refine ⟨K,hg,?_,?_⟩
  · obtain ⟨z,T,hz,he⟩:=Lift.of_periodic hk.orbit
    change range z=Lift.up '' K at he
    rw [←lift_eq he]
    rintro q ⟨⟨t,rfl⟩,_⟩
    exact hz.toTrajectory.affine_moving (hz.interior t).ne'
  intro q hq
  exact Wave.inside hg (fun q hq=>hr _ (he q hq)) (ridge0 hc hx hx.gap) hq
theorem wide (h:Ridge C x (b x) q):∀ᶠu in 𝓝 q,Ridge C x (b x) u:=by
  have h₁:Continuous (fun u:Plane=>(1+b x)*(1+C*u.2)):=by fun_prop
  have h₂ (i:ℝ):Continuous (rail C (b x) i):=by unfold rail;fun_prop
  filter_upwards [h₁.continuousAt.eventually_const_lt h.up,(h₂ _).continuousAt.eventually_const_lt h.low,
    (h₂ _).continuousAt.eventually_lt_const h.high] with u h₁ h₂ h₃ using ⟨h₁,h₂,h₃⟩
namespace Twin
variable (v:Twin p x y)
include v
theorem turn (hc:0<C) (hm:Move e p x y s h) (hp:Trajectory (flag e (g p C y h)) P)
    (ht:0<(P a).2) (hq:affine (P a)∈zone e C y) (hr:Ridge C x (b x) (path e C x y P a)):
    ∀ᶠu in 𝓝 a,DifferentiableAt ℝ (path e C x y P) u ∧ ContinuousAt (_root_.deriv (path e C x y P)) u ∧
      0≤wedge (vel (g p C x s) (path e C x y P u)) (_root_.deriv (path e C x y P) u):=by
  let Q:=path e C x y P
  have hc':Continuous (affine ∘ P):=affine_cont hp ht
  have hu (u:ℝ) (hu:affine (P u)∈zone e C y):DifferentiableAt ℝ Q u ∧ ContinuousAt (_root_.deriv Q) u:=by
    have he:_root_.deriv Q =ᶠ[𝓝 u] pace e p C x y h P:=by
      filter_upwards [hc'.continuousAt.eventually_mem ((open_zone e C y).mem_nhds hu)] with r hr
      exact (v.rate hc hp (hp.height_pos ht r) hr).deriv
    exact ⟨(v.rate hc hp (hp.height_pos ht u) hu).differentiableAt,
      (v.pace_c hc hc'.continuousAt hp.cont.continuousAt hu).congr_of_eventuallyEq he⟩
  filter_upwards [(hu a hq).1.continuousAt.eventually (wide hr),hc'.continuousAt.eventually_mem ((open_zone e C y).mem_nhds hq)]
    with t hv hw
  refine ⟨(hu t hw).1,(hu t hw).2,?_⟩
  have h₀:=hp.height_pos ht t
  rw [(v.rate hc hp h₀ hw).deriv]
  let z:=(rad e C (affine (P t))).1
  let u:=(rad e C (affine (P t))).2
  have hz:0<1+z:=xpos hw.1
  have hy: -1≤z:=by linarith only [hz]
  change Ridge C x (b x) (xy C z (u/J x y z)) at hv
  change 0≤wedge (vel _ (xy C z (u/J x y z))) (vec p C x y h z u (dir e*(P t).2))
  have hh:=(hv.frame hc v.old.gap).1
  rw [encodeU hc hz,encodeZ hc hz] at hh
  have hcmp:=v.flow hm hy (hw.2.trans_eq v.floor.symm) hh.le
  rw [v.flux hc hz]
  apply div_nonneg _ (by positivity)
  convert mul_nonneg hcmp (mul_nonneg (mul_pos h₀ (sq_pos_of_pos hc)).le (sq_nonneg (u/J x y z))) using 1;ring
theorem canvas (hc:0<C) (hm:Move e p x y s h) (hg:Orb p C x s G):
    ∃K,Nonempty (Screen (flag e (g p C y h)) (g p C x s) K):=by
  obtain ⟨K,hK,hv,hR⟩:=stage hc v.old hg
  let S:=inside e C x y '' closure (inner K)
  have hh:S⊆zone e C y:=by
    rintro _ ⟨q,hq,rfl⟩
    exact v.fits hc ((hR _ hq).positive v.old.gap) ((hR _ hq).within v.old.gap)
  refine ⟨K,⟨out e C x y,zone e C y,S,open_zone _ _ _,middle v.now,still _ _ _ _,
    (fun q hq=>(v.cont_out hc hq.1).continuousWithinAt),
    hK.compact_inner.image_of_continuousOn (fun q hq=>(v.cont_in hc ((hR _ hq).positive v.old.gap)).continuousWithinAt),
    ?_,hh,hK,hv,?_,fun _ h=>gate hc v.now (hh h)⟩⟩
  · exact fun q hq=>⟨_,subset_closure hq.2,v.undo hc hq.1.1⟩
  exact fun P hp a ha hq hr=>v.turn hc hm hp ha (hh hq) (hR _ (Guard.rim_closure hr))
theorem bends (hc:0<C) (hm:Move e p x y s h) (hg:Wake (F p C x s)) (hs:0<dir e*h):Wake (F p C y h):=by
  obtain ⟨G,hG⟩:=hg
  have ht:Turns (F p C x s):=by simpa only [Turns,Node.Focus,trace_jac,determinant_jac] using hG.focus
  obtain ⟨K,⟨H⟩⟩:=v.canvas hc hm (surrounds hc v.old ht hG.orbit)
  have ht:=v.turns hc hm ht hs
  have hh:=v.now.ready hc h
  have hv:∃G,(field (F p C y h).f).PeriodicOrbit G:=by
    cases e
    · exact Screen.lifts (w:=F p C y h) H hh ht (by rw [trace hc v.now];exact mul_neg_of_pos_of_neg hc (by simpa [dir] using hs))
    exact Echo.push_back (w:=F p C y h) H hh ht (by rw [trace hc v.now];exact mul_pos hc (by simpa [dir] using hs))
  obtain ⟨G,hG⟩:=hv
  exact ⟨_,hG,wraps hh ht _ hG,hh.zn.2.1⟩
end Twin
end Chambers.Skies.Median.Coast.Wave.Tide