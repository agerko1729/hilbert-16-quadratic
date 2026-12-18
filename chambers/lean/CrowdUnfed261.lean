import CrowdWall261

/-! An unoccupied strong focus cannot carry a circuit if small
inward biases still preclude periodic orbits. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine Chambers.Limit Chambers.Lift
variable {g : Coeff} {d : ℝ} {K : Set Plane}

theorem Guard.source_orbit (h : Guard g K) (hd : d<0) (ht : 0<tr (bias g d) 0)
    (he : 0<det (bias g d) 0) (hf : (zeros (bias g d)).Finite) :
    ∃G, (field (bias g d)).PeriodicOrbit G ∧ G ⊆ inner K ∧ FourCycles.Surrounds G 0 := by
  let f := bias g d
  have hr := h.toRotor.biased d
  obtain ⟨z,hz,hw,hp,_⟩ := h.launch hr
  obtain ⟨b,hb,hu⟩ := energy_floor ⟨hr.base,he,ht⟩ hz hw
  let S := closure (inner K) ∩ {p | b ≤ Collar.energy f 0 p}
  have hc : Continuous (Collar.energy f 0) := by
    unfold Collar.energy Collar.metric Collar.dot act; fun_prop
  have hs : Box f S := h.shell hd.ne
    (h.compact_inner.inter_right (isClosed_le continuous_const hc)) inter_subset_left (by
      intro he
      have ha : b ≤ Collar.energy f 0 0 := he.2
      simp [Collar.energy,Collar.metric,Collar.dot,act_zero] at ha
      exact hb.not_ge ha)
  obtain ⟨G,hg,hh⟩ := hs.forward hf hz hw ((eventually_ge_atTop 0).mono (fun t ht =>
    ⟨subset_closure (h.run_fwd hz hd hw hp ht),hu t ht⟩))
  exact ⟨G,hg,h.strict_inner hd.ne hg (hh.trans inter_subset_left)⟩
end Chambers.Wheel

namespace Chambers.Fence.Crowd
open Chambers.Affine
open Offset (Raw)
open Tests (Normal right X Present At)
open Wheel (Safe)
variable {p : Raw} {f : Coeff} {m : Plane}

theorem unfed (h : Normal f) (hc : Stable f) (hs : SimpleZeros f) (hi : ¬badInfinity f)
    (hd : 0<det f 0) (ht : 0<tr f 0) (hf : Node.Focus (jac f 0)) : Safe f 0 := by
  have hr : Wheel.Rotor f := by
    refine ⟨h.zero,fun u hu => pos_of_mul_pos_right (hf.sign hu) ?_⟩
    simpa [jac] using h.pole.le
  have ha : ∀ᶠ g in 𝓝 f,0<tr g 0 := by
    have hu : Continuous (fun g : Coeff=>tr g 0) := by unfold tr;fun_prop
    exact hu.continuousAt.eventually_const_lt ht
  have he := (Wheel.bias_limit f (-1)).eventually
    (ha.and (hc.and (Wheel.nearby (leading_of_good_infinity hi) hs hd)))
  obtain ⟨d,hd',ht',hc',hh,hv⟩ := ((show ∀ᶠ d in 𝓝[>] (0:ℝ),0<d from self_mem_nhdsWithin).and he).exists
  intro K hK _
  obtain ⟨G,hG,_,hm⟩ := (hK.guard hr hd).source_orbit (mul_neg_of_neg_of_pos (by norm_num) hd') ht' hv hh
  have hh := ((test (h.biased _) hc' ht'.ne').2 G hG hm).1
  rw [field_trace] at hh
  linarith only [hh,ht']

theorem sink_safe (h : condition p) (hs : SimpleZeros p.make) (hz : vel p.make m=0)
    (hy : 0<m.2) (hf : (tr p.make m)^2<4*det p.make m) (ht : tr p.make m<0) : Safe p.make m := by
  have a := Tests.map_right p
  have he : vel (right p).make (X m)=0 := by rw [←Tests.mx_formula,a.forward,Node.neg_vel,hz,neg_zero,act_zero]
  apply Safe.rev
  apply Safe.pull a
  rw [Tests.mx_formula]
  have k := Tests.back he (show 0<(X m).2 from hy)
  obtain ⟨ha,hb⟩ := k.eigenvalues (X m)
  simp only [act_id,add_neg_cancel,Tests.right_trace,Tests.right_det] at ha hb
  apply Safe.pull k
  rw [act_id,add_neg_cancel]
  apply unfed (Tests.normal (p:=right p) (show 0<(X m).2 from hy)) (rec_stable h hs hz)
    (Wheel.simple_push k (Wheel.simple_push a (Wheel.simple_rev hs)))
    (mt k.inverse.infinity (mt a.inverse.infinity (Node.neg_infinity h.1.infinity)))
  · rw [hb];linarith only [hf,sq_nonneg (tr p.make m)]
  · rw [ha];exact neg_pos.mpr ht
  rwa [Node.Focus,trace_jac,determinant_jac,ha,hb,neg_sq]

end Chambers.Fence.Crowd
