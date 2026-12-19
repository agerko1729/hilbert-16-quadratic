import TridentTest261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Trident
open FourCycles (Params Loop)
open ChamberFlightRadius (euclid)
open ChamberFlightPeriod (offset)
open Ascend.Basin (Area code form Patch Parcel)
variable {p:Params} {m:Plane} {r:ℝ}

open ChamberFlightPeriod (offsetBound)
theorem uniformTest (h:Area p) (hq:p.q<0) {K:Set Plane} (hk:IsCompact K)
    (safe:∀ z,qualifies p m r z → p.field.eval z=0 → 0<p.field.trace z):
    ∃ d>0,∀ᶠ v:Patch×Plane in 𝓝 (code p,m), ∀ z∈K, qualifies (form v.1) v.2 r z →
      d≤d⁻¹*euclid ((form v.1).field.eval z)^2+(form v.1).field.trace z:=by
  have hw:∀ᶠ v:(Patch×Plane)×ℝ in 𝓝 ((code p,m),0), ∀ z∈K, 0≤v.2 →
      qualifies (form v.1.1) v.1.2 r z → 0≤test (form v.1.1) z v.2:=
    hk.eventually_forall_of_forall_eventually fun z _=>point h hq safe z
  obtain ⟨V,hV,I,hI,hi⟩:=mem_nhds_prod_iff.mp hw
  obtain ⟨d,hd,hdi⟩:= ((show ∀ᶠ x:ℝ in 𝓝[>] 0,0<x from self_mem_nhdsWithin).and
    (show ∀ᶠ x:ℝ in 𝓝[>] 0,x∈I from nhdsWithin_le_nhds hI)).exists
  refine ⟨d,hd,?_⟩
  filter_upwards [hV] with v hv z hz hu
  have ht:0≤test (form v.1) z d:=hi (show (v,d)∈V×ˢI from ⟨hv,hdi⟩) z hz hd.le hu
  apply le_of_mul_le_mul_left _ hd
  rw [mul_add,←mul_assoc,mul_inv_cancel₀ hd.ne',one_mul]
  unfold test at ht;linarith only [ht]
theorem pack (h:Area p) (hq:p.q<0):
    ∃ (K:Set Plane) (B:ℝ),IsCompact K ∧ 0<B ∧ ∀ᶠ v:Patch in 𝓝 (code p),
      ∀ (m:Plane) (L:Loop (form v).field),m∈(form v).field.good → 0<m.2 →
      FourCycles.Surrounds (range L.z) m → (∀ t,0<(L.z t).2) → ∀ z∈range L.z,
        z∈K ∧ 0<Y (form v) z ∧ |offset (form v) z| ≤ B ∧ z.2≤B:=by
  let b:=|top p|+1
  let X:=|span p b|+1
  let B:=b+|offsetBound p X b|+1
  have hb:0<b:=by unfold b; positivity
  have hv:1+2*p.q≠0:=h.bank.ne'
  have hh: -p.q≠0:=neg_ne_zero.mpr hq.ne
  have hs:ContinuousAt (fun v:Patch=>span (form v) b) (code p):=by
    unfold span form;fun_prop (disch:=assumption)
  have he:ContinuousAt (fun v:Patch=>offsetBound (form v) X b) (code p):=by
    unfold offsetBound Params.t form;fun_prop (disch:=assumption)
  refine ⟨Icc (-X) X ×ˢ Icc 0 b,B,isCompact_Icc.prod isCompact_Icc,by unfold B;positivity,?_⟩
  filter_upwards [vicinity h hq,(cont_data h hq 0).2.1.eventually_lt_const (show top p<b by
    unfold b;linarith only [le_abs_self (top p)]),hs.eventually_lt_const (show span p b<X by
    unfold X;linarith only [le_abs_self (span p b)]),he.eventually_lt_const (show offsetBound p X b<B by
    unfold B;linarith only [hb,le_abs_self (offsetBound p X b)])] with v hw hl hu ho m L hm hy hc hp
  obtain ⟨s⟩:=FourCycles.Oblique.negative_frame hw.1.left hw.1.right hw.1.theta
  obtain ⟨_,ht,hz⟩:=names s hw.2
  have hk:=heights s hw.1.pos hw.1.left hm hy hc hp
  rw [ht] at hl
  have H:∀ z∈range L.z,0≤z.2 ∧ z.2≤b:=fun z e=>⟨(hk _ e).1.le,(hk _ e).2.1.trans hl.le⟩
  intro z e
  have hX:|z.1|≤X:=(abscissa hw.1.right H _ e).trans hu.le
  have hY:|z.2|≤b:=by rw [abs_of_nonneg (H _ e).1];exact (H _ e).2
  exact ⟨⟨abs_le.mp hX,H _ e⟩,(hz z).symm ▸ (hk _ e).2.2,
    (ChamberFlightPeriod.bounded hX hY).2.trans ho.le,(H _ e).2.trans (by unfold B;linarith [abs_nonneg (offsetBound p X b)])⟩
end Chambers.Trident