import PorticoAlone261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
variable {P:Plane→Plane} {R a b:ℝ} {z:ℝ→Plane}
structure Tent (f g:Coeff) (K:Set Plane) (P:Plane→Plane) (R:ℝ):Prop where
  guard:Guard f K
  knots:(zeros f).Finite
  smooth:∀p∈Metric.closedBall (0:Plane) R,DifferentiableAt ℝ P p
  clear:∀p∈hold P R K,p∈Metric.ball 0 R
  push:∀p∈hold P R K,P p∈rim K→Tilt f K (P p) (fderiv ℝ P p (vel g p))
  radial:∀p∈hold P R K,P p∈rim K→Tilt f K (P p) (fderiv ℝ P p (-p))
namespace Tent
variable (h:Tent f g K P R)
include h
theorem compact:IsCompact (hold P R K):=(isCompact_closedBall (0:Plane) R).of_isClosed_subset
  ((show ContinuousOn P (Metric.closedBall (0:Plane) R) from fun p hp=>(h.smooth _ hp).continuousAt.continuousWithinAt).preimage_isClosed_of_isClosed
    Metric.isClosed_closedBall isClosed_closure) inter_subset_left
theorem inside:IsOpen (core P R K):=by
  refine isOpen_iff_mem_nhds.mpr fun p hp=>?_
  exact inter_mem (Metric.isOpen_ball.mem_nhds hp.1)
    ((h.smooth _ (Metric.ball_subset_closedBall hp.1)).continuousAt.preimage_mem_nhds ((inner_open h.guard.finiteSize.isClosed).mem_nhds hp.2))
omit h in
theorem part:core P R K⊆hold P R K:=fun _ hp=>⟨Metric.ball_subset_closedBall hp.1,subset_closure hp.2⟩
theorem crossing (ha:z t∈hold P R K) (hn:z t∉core P R K) (hd:HasDerivAt z (-z t) t):
    (∀ᶠs in 𝓝[<] t,z s∉core P R K) ∧ (∀ᶠs in 𝓝[>] t,z s∈core P R K):=by
  have hu:=h.clear _ ha
  have he: P (z t)∈rim K:=(h.guard.closure_cases ha.2).resolve_left fun ht=>hn ⟨hu,ht⟩
  have hp:=((h.smooth _ ha.1).hasFDerivAt.comp_hasDerivAt t hd)
  obtain ⟨hs,hp⟩:=Portico.crossing (z:=P ∘ z) h.guard h.knots he hp (h.radial _ ha he)
  exact ⟨hs.mono fun _ h he=>h he.2,
    ((hd.continuousAt.eventually (Metric.isOpen_ball.mem_nhds hu)).filter_mono nhdsWithin_le_nhds).and hp⟩
theorem stays (hz:∀t∈Icc a b,HasDerivAt z (-z t) t) (ha:z a∈core P R K) (hab:a≤b):z b∈core P R K:=by
  by_contra hn
  let J:=Icc a b∩z ⁻¹' (core P R K)ᶜ
  have hc:ContinuousOn z (Icc a b):=fun t ht=>(hz t ht).continuousAt.continuousWithinAt
  have hk:IsCompact J:=isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc h.inside.isClosed_compl) inter_subset_left
  obtain ⟨r,⟨hr,hr'⟩,hm⟩:=hk.exists_isLeast ⟨b,⟨hab,le_rfl⟩,hn⟩
  have ht:=hr.1.lt_of_ne (fun he=>hr' (he ▸ ha))
  have hu:∀ᶠu in 𝓝[<] r,z u∈core P R K:=by
    filter_upwards [Ioo_mem_nhdsLT ht] with u hu
    by_contra! hh
    exact hu.2.not_ge (hm ⟨⟨hu.1.le,hu.2.le.trans hr.2⟩,hh⟩)
  have hd:=hz r hr
  have hv:=h.compact.isClosed.mem_of_tendsto (hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (hu.mono fun _ h=>part h)
  obtain ⟨_,ha,hb⟩:=(hu.and (h.crossing hv hr' hd).1).exists
  exact hb ha
theorem enters (hz:∀t∈Icc a b,HasDerivAt z (-z t) t) (ha:z a∈hold P R K) (hab:a<b):z b∈core P R K:=by
  by_cases hn:z a∈core P R K
  · exact h.stays hz hn hab.le
  obtain ⟨t,ht,hm⟩:=(((h.crossing ha hn (hz a ⟨le_rfl,hab.le⟩)).2).and (Ioo_mem_nhdsGT hab)).exists
  exact h.stays (fun _ hu=>hz _ ⟨hm.1.le.trans hu.1,hu.2⟩) ht hm.2.le
theorem shrink (ha:p∈hold P R K) (hx:0<x) (hy:x<1):x • p∈core P R K:=by
  let z:=fun t:ℝ=>Real.exp (-t) • p
  have hv (t:ℝ):HasDerivAt z (-z t) t:=by
    apply (((hasDerivAt_id' t).fun_neg.exp).smul_const p).congr_deriv
    simp [z]
  have he:z 0=p:=by simp [z]
  have ht:=h.enters (fun t _=>hv t) (he.symm ▸ ha) (neg_pos.mpr (Real.log_neg hx hy))
  simpa [z,Real.exp_log hx] using ht
end Tent
def Radial (g:Coeff) (K:Set Plane) (P:Plane→Plane) (R:ℝ):=∀p∈hold P R K,p≠0→0<Wheel.spin g p
lemma Tent.film (h:Tent f g K P R) (hi:Radial g K P R):Film f g K P R:=⟨h.guard,h.knots,h.smooth,h.clear,h.push,hi⟩
variable {A:ℝ→Plane→Plane}
lemma Radial.near (h:Radial g K (A t) R) (hg:Rotor g) (hc:Continuous (uncurry A)):
    ∀ᶠs in 𝓝 t,Radial g K (A s) R:=by
  have hh:∀ᶠs in 𝓝 t,∀p∈Metric.closedBall (0:Plane) R,A s p∈closure (inner K)→p≠0→0<Wheel.spin g p:=by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro p hp
    by_cases hn:p=0
    · subst p
      have ht:ContinuousAt (fun q:ℝ×Plane=>(g,q.2)) (t,0):=by fun_prop
      exact (ht.eventually (center hg)).mono fun _ hv _ hh=>hv hg.base hh
    by_cases hi:A t p∈closure (inner K)
    · have hv:Continuous (fun q:ℝ×Plane=>Wheel.spin g q.2):=by unfold Wheel.spin wedge vel hom;fun_prop
      exact ((hv.tendsto (t,p)).eventually_const_lt (h _ ⟨hp,hi⟩ hn)).mono fun _ he _ _=>he
    exact ((hc.tendsto (t,p)).eventually (isClosed_closure.isOpen_compl.mem_nhds hi)).mono fun _ hh he=>(hh he).elim
  exact hh.mono fun _ hi _ hp=>hi _ hp.1 hp.2
lemma Tent.trips (h:Tent f g K P R) (ha:Alone g) (hi:¬Radial g K P R):∃G p,(field g).PeriodicOrbit G ∧ p∈G ∧ p∈core P R K:=by
  unfold Radial at hi;push Not at hi
  obtain ⟨p,hp,hn,hv⟩:=hi
  obtain ⟨G,hG⟩:=ha.find
  have hh:=ha.rule hG
  obtain ⟨r,hr,hp'⟩:=hh.point hn
  have hs:r<1:=by
    by_contra! he
    rcases he.eq_or_lt with he|he
    · rw [←he,one_smul] at hp'
      exact hv.not_gt (Hinge.disk_spin hh hG (Guard.rim_closure hp') hn)
    have hu:=rim_inner hp' ⟨(inv_pos.mpr hr).le,inv_lt_one_of_one_lt₀ he⟩
    rw [inv_smul_smul₀ hr.ne'] at hu
    exact hv.not_gt (hh.positive hu hn)
  exact ⟨G,_,hG,hp'.1,h.shrink hp hr hs⟩
lemma Alone.thread (h:Alone g) (hc:Continuous (uncurry A)) (hs:∀t∈Icc x y,Tent f g K (A t) R)
    (hg:Radial g K (A x) R):∀t∈Icc x y,Radial g K (A t) R:=by
  apply Data.suggest (A:=id) (B:=fun t=>Radial g K (A t) R) hg continuous_id.continuousOn (fun _ hh=>hh.near h.rot hc)
  intro t ht hf
  have he:=hs t ⟨ht.1.le,ht.2⟩
  by_contra hn
  obtain ⟨G,p,hG,hp,hv⟩:=he.trips h hn
  have hm:Continuous (fun s=>A s p):=hc.comp (continuous_id.prodMk continuous_const)
  have hh:∀ᶠs in 𝓝 t,A s p∈inner K:=(hm.tendsto t).eventually ((inner_open he.guard.finiteSize.isClosed).mem_nhds hv.2)
  obtain ⟨s,ha,hb,hd⟩:=(hf.and_eventually ((hh.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT ht.1))).exists
  exact h.avoid ((hs s ⟨hd.1.le,hd.2.le.trans ht.2⟩).film ha) hG hp ⟨hv.1,hb⟩
end Chambers.Portico
