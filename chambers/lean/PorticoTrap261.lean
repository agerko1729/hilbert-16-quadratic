import PorticoPoint261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
variable {P:Plane→Plane} {R a b:ℝ} {z:ℝ→Plane}
def hold (P:Plane→Plane) (R:ℝ) (K:Set Plane):=Metric.closedBall 0 R∩P ⁻¹' closure (inner K)
def core (P:Plane→Plane) (R:ℝ) (K:Set Plane):=Metric.ball 0 R∩P ⁻¹' inner K
structure Wall (f g:Coeff) (K:Set Plane) (P:Plane→Plane) (R:ℝ):Prop where
  guard:Guard f K
  knots:(zeros f).Finite
  smooth:∀p∈Metric.closedBall (0:Plane) R,DifferentiableAt ℝ P p
  clear:∀p∈hold P R K,p∈Metric.ball 0 R
  push:∀p∈hold P R K,P p∈rim K→Bound f K (P p) (fderiv ℝ P p (vel g p))
  spin:∀p∈hold P R K,p≠0→0<Wheel.spin g p
namespace Wall
variable (h:Wall f g K P R)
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
theorem crossing (ha:z t∈hold P R K) (hn:z t∉core P R K) (hd:HasDerivAt z ((field g).eval (z t)) t):
    (∀ᶠs in 𝓝[<] t,z s∉core P R K) ∧ (∀ᶠs in 𝓝[>] t,z s∈core P R K):=by
  rw [field_eval] at hd
  have hu:=h.clear _ ha
  have he: P (z t)∈rim K:=(h.guard.closure_cases ha.2).resolve_left fun ht=>hn ⟨hu,ht⟩
  have hp:=((h.smooth _ ha.1).hasFDerivAt.comp_hasDerivAt t hd)
  obtain ⟨hs,hp⟩:=cross (z:=P ∘ z) h.guard h.knots he hp (h.push _ ha he)
  exact ⟨hs.mono fun _ h he=>h he.2,
    ((hd.continuousAt.eventually (Metric.isOpen_ball.mem_nhds hu)).filter_mono nhdsWithin_le_nhds).and hp⟩
theorem stays (hz:(field g).ArcODE z a b) (ha:z a∈core P R K) (hab:a≤b):z b∈core P R K:=by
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
theorem enters (hz:(field g).ArcODE z a b) (ha:z a∈hold P R K) (hab:a<b):z b∈core P R K:=by
  by_cases hn:z a∈core P R K
  · exact h.stays hz hn hab.le
  obtain ⟨t,ht,hm⟩:=(((h.crossing ha hn (hz a ⟨le_rfl,hab.le⟩)).2).and (Ioo_mem_nhdsGT hab)).exists
  exact h.stays (fun _ hu=>hz _ ⟨hm.1.le.trans hu.1,hu.2⟩) ht hm.2.le
theorem traps:(field g).Traps (hold P R K):=by
  intro z a b hz ha t ht
  rcases ht.1.eq_or_lt with rfl|hh
  · exact ha
  exact part (h.enters (fun _ hu=>hz _ ⟨hu.1,hu.2.trans ht.2⟩) ha hh)
theorem turns:FourCycles.Rotation.Turns (field g) (hold P R K \ {0}):=by
  intro p hp;rw [field_eval];exact (h.spin _ hp.1 hp.2).ne'
end Wall
end Chambers.Portico
