import SkiesCoastShrink261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast
open Chambers.Affine FourCycles Confinement Restoration One.Stable
variable {f:Coeff} {m:Chambers.Plane} {x y:ℝ}
theorem window {P:Coeff→ℝ→Prop} (hu:∀ᶠ u:Coeff×ℝ in 𝓝 (f,0),P u.1 u.2):∃r>0,∀ᶠ g in 𝓝 f,∀x∈Ioo 0 r,P g x:=by
  obtain ⟨A,hA,K,hK,h⟩:=mem_nhds_prod_iff.mp hu
  obtain ⟨a,b,hab,hb⟩:=mem_nhds_iff_exists_Ioo_subset.mp hK
  refine ⟨b,hab.2,?_⟩
  filter_upwards [hA] with g hg x hx
  exact h (show (g,x)∈A×ˢK from ⟨hg,hb ⟨hab.1.trans hx.1,hx.2⟩⟩)
theorem near_hit (hz:ZeroTrace (field f) m) {R:ℝ} (hR:0<R):
    ∃r>0,∀ᶠ g in 𝓝 f,vel g m=0→∀x∈Ascend.hits (field g) m,x<r→
      ∃G∈Chambers.Hopf.small g m R,G∩markRay m={launch m x}:=by
  obtain ⟨H⟩:=hz.sectionFlow
  have hi:0<(Signed.endOf H (origin (field f) m)).1:=by rw [Signed.end_base H hz];exact zero_lt_one
  have ht:=((Signed.end_analytic H).continuousAt.fst.eventually_const_lt hi).and
    (FourCycles.Confinement.Hopf.track H hz hR)
  let F:=fun u:Coeff×ℝ=>((Flow.coefficients (field u.1),m),u.2)
  have hv:Continuous F:=((physical_params.comp continuous_fst).prodMk continuous_const).prodMk continuous_snd
  have hu:∀ᶠ u:Coeff×ℝ in 𝓝 (f,0),vel u.1 m=0→u.2∈Ascend.hits (field u.1) m→
      ∃G∈Chambers.Hopf.small u.1 m R,G∩markRay m={launch m u.2}:=by
    filter_upwards [(hv.tendsto (f,0)).eventually ht] with u hh he hx
    have hz:=(field_eval _ _).trans he
    obtain ⟨G,hG,hq⟩:=hx.1.orbit hz (sub_eq_zero.mp hx.2)
    have hk:launch m u.2∈G:=(hG.symm ▸ mem_singleton _ : launch m u.2∈G∩markRay m).1
    obtain ⟨ha,hb⟩:=hh
    simp only [F,Flow.field_coefficients] at hb
    obtain ⟨he,hd⟩:=hb hz G hq.1 hk
    let y:=FourCycles.Confinement.Hopf.advance H (F u)
    have hy:0<y:=mul_pos hx.1.pos ha
    have hv:launch m y∈G∩markRay m:=⟨he,by simp [markRay,launch,hy]⟩
    rw [hG] at hv
    exact ⟨G,⟨hq.1,hd (launch_injective m hv)⟩,hG⟩
  obtain ⟨r,hr,hh⟩:=window (P:=fun g x=>vel g m=0 → x∈Ascend.hits (field g) m →
       ∃G∈Chambers.Hopf.small g m R,G∩markRay m={launch m x}) hu
  exact ⟨r,hr,hh.mono (fun _ h he x hx hv=>h x ⟨hx.1.pos,hv⟩ he hx)⟩

theorem lead_slope (hg:m∈(field f).good) (hh:(field f).T (1,0)=0)
    (hx:x∈Ascend.hits (field f) m) (ha:∀r∈Ascend.hits (field f) m,r ≤ x → r = x):
    tr f m*deriv (Confinement.delta (field f) m) x≤0:=by
  obtain ⟨G,hm,hG⟩:=hx.1.orbit hg.1 (sub_eq_zero.mp hx.2)
  have hj:launch m x∈G:=(hm.symm ▸ mem_singleton _ : launch m x∈G∩markRay m).1
  have hd:=disk_return hG.periodic (periodic_inside hG.periodic hg hh hj) hg.1 hh hx.1.pos hj
  have ht:∀ᶠ b in 𝓝[>] (0:ℝ),b∈Ioo 0 x:=Ioo_mem_nhdsGT hx.1.pos
  rw [←field_trace]
  rcases lt_trichotomy ((field f).trace m) 0 with hr|hr|hr
  · obtain ⟨b,hb,hv⟩:=(ht.and ((sink_sign ⟨hg,hr⟩).filter_mono nhdsWithin_le_nhds)).exists
    have hi (r:ℝ) (hr:r∈Icc b x):=hd r ⟨hb.1.trans_le hr.1,hr.2⟩
    obtain ⟨r,hq,he,hj⟩:=find_cross true (f:=Confinement.delta (field f) m) hb.2
      (fun r hr=>((hi r hr).regular hg.1).1.sub analyticAt_id) ⟨(hv (hd _ ⟨hb.1,hb.2.le⟩)).le,hx.2.ge⟩
    exact mul_nonpos_of_nonpos_of_nonneg hr.le ((ha _ ⟨hi r hq,he⟩ hq.2) ▸ hj)
  · rw [hr,zero_mul]
  obtain ⟨b,hb,hv⟩:=(ht.and ((Confinement.source_sign hg hr).filter_mono nhdsWithin_le_nhds)).exists
  have hi (r:ℝ) (hr:r∈Icc b x):=hd r ⟨hb.1.trans_le hr.1,hr.2⟩
  obtain ⟨r,hq,he,hj⟩:=find_cross false (f:=Confinement.delta (field f) m) hb.2
    (fun r hr=>((hi r hr).regular hg.1).1.sub analyticAt_id) ⟨(hv (hd _ ⟨hb.1,hb.2.le⟩)).le,hx.2.le⟩
  exact mul_nonpos_of_nonneg_of_nonpos hr.le ((ha _ ⟨hi r hq,he⟩ hq.2) ▸ hj)
end Chambers.Skies.Median.Coast