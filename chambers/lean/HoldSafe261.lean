import HoldDrive261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold
open Chambers.Affine Wheel
open Node.Elliptic (Testable Protected)
variable {f : Coeff} {K B : Set Plane}
structure Apex (f:Coeff) : Prop where
  rotor : Rotor f
  det : 0<Chambers.det f 0
  trace : tr f 0=0
  inf : ¬badInfinity f
  nodal : leadingTag f=0
  angle : angularTag f=1
  simple : SimpleZeros f
  other : ∀p,vel f p=0 → 0<Chambers.det f p → p≠0 → 0<tr f p ∧ Twin.Pair.Absent f p
  test : Testable f
theorem Apex.surrounds (h:Apex f) (G:Set Plane) (hg:(field f).PeriodicOrbit G) : FourCycles.Surrounds G 0 := by
  obtain ⟨q,⟨hz,ht⟩,hb,_⟩:=FourCycles.periodic_orbit_mark hg
  rw [field_eval] at hz
  rw [field_trace,field_det] at ht
  rcases eq_or_ne q 0 with rfl|hn
  · exact hb
  have hv:0<Chambers.det f q := by linarith only [ht,sq_nonneg (tr f q)]
  exact ((h.other q hz hv hn).2.none ⟨hz,hv,.inr ⟨_,hg,hb⟩⟩).elim
theorem Apex.rim (h:Apex f) (hc:circuit f): ∃K,Guard f K ∧ Separate f K:=by
  obtain ⟨N⟩:=network_of_circuit hc
  obtain ⟨q,K,hz,hf,hK,hh⟩:=anchored_network (N.interior h.inf (by rw [h.nodal];norm_num)) h.simple h.inf h.rotor.base h.det
  rcases eq_or_ne q 0 with rfl|hn
  · exact ⟨K,hK.guard h.rotor h.det,hh⟩
  have hb : 0<Chambers.det f q := by
    rw [Node.Focus,trace_jac,determinant_jac] at hf
    linarith only [hf,sq_nonneg (tr f q)]
  exact ((h.other q hz hb hn).2.safe hf _ hK hh).elim
theorem Apex.safe (h:Apex f) (hp:Protected f) : ¬circuit f := by
  intro hc
  obtain ⟨K,hK,hsep⟩:=h.rim hc
  obtain ⟨B,hB,hz,hg⟩ := hp
  have ha {p} (hp : p∈Lift.up '' B) (he : p∈Limit.fixed f) : 0<p.2 ∧ affine p=0 := by
    obtain ⟨q,hq,rfl⟩ := hp
    have hh := Wheel.up_pos q
    have h₁ := (finite_zero hh.ne' he.2).2
    rw [Lift.affine_up] at h₁ ⊢
    exact ⟨hh,hz _ hq h₁⟩
  have h₁ : ∀ p∈Lift.up '' B, p∈Limit.fixed f → Angle.focus f p := by
    intro p hp he
    obtain ⟨hw,hq⟩ := ha hp he
    exact ⟨he,hw,by rw [hq,h.trace];linarith only [h.det]⟩
  let S := affine ⁻¹' Wheel.inner K
  have ho := inner_open hK.finiteSize.isClosed
  have h₂ : ∀ p∈Lift.up '' B, p∈Limit.fixed f → S∈𝓝 p := by
    intro p hp he
    obtain ⟨hw,hq⟩ := ha hp he
    exact (Ridge.affine_cont hw).preimage_mem_nhds (ho.mem_nhds (hq.symm ▸ hK.origin))
  have h₃ : ∀ z T, ClosedOrbit f z T → ∀ t, S∈𝓝 (z t) := by
    intro z T hz t
    have he := hK.enclosed hsep h.det hz.projects (h.surrounds _ hz.projects)
    exact (Ridge.affine_cont (hz.interior t)).preimage_mem_nhds (ho.mem_nhds (he (mem_range_self t)))
  have hb := Limit.focus_capture (Limit.simple_finite_fixed h.simple h.inf)
    (hB.image Lift.continuous_up).isClosed h₁ h₂ h₃
  apply h.test.remove hK h.simple h.det h.trace.ge h.inf h.nodal h.angle
  apply Eventually.frequently
  filter_upwards [(bias_limit f 2).eventually (hg.and hb),self_mem_nhdsWithin] with d hh hd
  have ht : 0<tr (bias f (2*d)) 0 := by rw [bias_tr,h.trace];linarith only [show 0<d from hd]
  obtain ⟨G,hG,hs⟩ := hh.1 ⟨(h.rotor.biased _).base,ht⟩
  obtain ⟨z,T,hz,he⟩ := Lift.of_periodic hG
  have hv := hh.2 z T hz (he.subset.trans (image_mono hs))
  refine ⟨G,hG,?_⟩
  rw [←lift_eq he]
  rintro _ ⟨s,rfl⟩;exact hv (mem_range_self s)

end Chambers.Sct.Hold