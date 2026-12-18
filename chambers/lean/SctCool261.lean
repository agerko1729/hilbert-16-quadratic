import SctSlide261
import SctHighClean261
import SctRaiseZ261

/-! A detour near an angular collision entirely within
    the high-ratio sink sector. All clean negative-slope
    weak attractors reach the matched component. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Base
variable {P Q : Base} {s t : ℝ} {f : Coeff}

theorem Calm.sign (h : P.Calm) (hz : P.z≤0) : P.d<0 := by
  by_contra! hn
  rcases hz.eq_or_lt with he|he
  · have hv:=h.1.zero
    simp [cubic,he] at hv
    have hk := h.2.2
    unfold first SecWeak.ell at hk
    rw [sub_eq_zero.mp hv] at hk
    linarith only [hk,mul_nonneg (show 0≤1+P.b by linarith only [h.1.gap.bpos]) hn]
  have hv:= (h.1.op.valid (neg_pos.mpr he)).negative (neg_nonpos.mpr hn)
  rw [P.op_first] at hv;linarith only [h.2.2,hv]

theorem around_zero (h : P.Loose) (he : P.z=0) :
    ∀ᶠ Q in 𝓝 P, ∀ t∈Icc Q.z 0, Q.openAt t := by
  have hv : Continuous (fun r : Base×ℝ => r.1.along r.2) := by
    have hh (r : Base×ℝ) : 1+r.2^2≠0 := by positivity
    unfold along height slice a b Base.h;fun_prop (disch:=apply hh)
  have hw : P.openAt 0 := by rw [←he,openAt,h.along];exact h.middle
  have hu := (isOpen_lt (cont_w.comp hv) (cont_k.comp hv)).mem_nhds (x:=(P,0)) hw
  obtain ⟨V,hV,W,hW,hS⟩ := mem_nhds_prod_iff.mp hu
  obtain ⟨l,r,hr,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hW
  have hz : Continuous z := by unfold z;fun_prop
  filter_upwards [hV,hz.continuousAt.eventually_const_lt (hr.1.trans_eq he.symm)] with Q hQ hz t ht
  exact hS (show (Q,t)∈V×ˢW from ⟨hQ,hs ⟨hz.trans_le ht.1,ht.2.trans_lt hr.2⟩⟩)

def Sliding (P : Base) := ∀ t∈Icc (0:ℝ) 1, (P.slide t).Stable

theorem Sliding.loose (hu : P.Sliding) (v : P.Loose) (ht : t∈Icc (0:ℝ) 1) : (P.slide t).Loose :=
  ⟨(hu t ht).1,(P.moving t).2.2,by rw [(P.moving t).1,(P.moving t).2.1];exact v.middle⟩

theorem Sliding.choose (hu : P.Sliding) (v : P.Loose) (hz : P.z<0) (hc : P.Chosen f) : negativeAccess f := by
  have hm := (hu 0 ⟨le_rfl,zero_le_one⟩).2.2.2.1
  rw [(P.moving 0).1] at hm
  have hk := hm.trans v.middle
  have he : (P.slide 0).z=0 := zero_mul _
  have hp := around_zero (hu.loose v ⟨le_rfl,zero_le_one⟩) he
  have hv : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x∈Icc (P.slide t).z 0, (P.slide t).openAt x :=
    (((P.sliding hk).tendsto 0).eventually hp).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,hv⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 1 from Ioo_mem_nhdsGT zero_lt_one).and hv).exists
  have hS : ∀ Q∈P.slide '' Icc t 1,Q.Calm := by
    rintro _ ⟨u,h,rfl⟩
    have h₁ : u∈Icc (0:ℝ) 1 := ⟨ht.1.le.trans h.1,h.2⟩
    have hh := hu u h₁
    exact (hu.loose v h₁).high_clean (mul_neg_of_pos_of_neg (ht.1.trans_le h.1) hz) hh.2.2.1 hh.2.2.2.2
  have h₁ := mem_image_of_mem P.slide (right_mem_Icc.mpr ht.2.le)
  have h₂ := mem_image_of_mem P.slide (left_mem_Icc.mpr ht.2.le)
  rw [P.slide_one v.zero hk] at h₁
  have hc := hc.wall (isPreconnected_Icc.image _ (P.sliding hk).continuousOn) hS h₁ h₂
  exact (hS _ h₂).pass (mul_neg_of_pos_of_neg ht.1 hz).le (hu _ ⟨ht.1.le,ht.2.le⟩).2.1 hv hc

theorem blockedAt.slide (h : P.blockedAt t) (hg : P.Loose) (ht : t≤0) :
    ∀ᶠ s in 𝓝 t, (P.along s).Sliding := by
  have hS : (P.along t).Sliding := fun _ hu =>
    endpoint hg.gap (P.zero_at _) h.2.1 ht (h.trace ht) hu
  have hk : 0<(P.along t).k := by
    have he := (hS 0 ⟨le_rfl,zero_le_one⟩).2.2.2.1
    rwa [((P.along t).moving 0).1,←h.2.1] at he
  apply (P.cont_along.tendsto t).eventually
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro u hu
  exact ((P.along t).cont_slide u hk).tendsto.eventually (open_stable.eventually_mem (hS u hu))

theorem Calm.negative (h : P.Calm) (hz : P.z≤0) (hf : P.Chosen f) : negativeAccess f := by
  by_cases he : ∀ x∈Icc P.z 0, P.openAt x
  · exact h.pass hz (h.sign hz) he hf
  obtain ⟨t,ht,hb⟩ := h.1.block he
  obtain ⟨s,hs,hslide⟩ := ((show ∀ᶠ s in 𝓝[<] t,s∈Ioo P.z t from Ioo_mem_nhdsLT hb.1).and
    ((hb.slide h.1 ht).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨h,hc,_⟩ := h.rise hs.1.le (fun _ hx => hb.2.2 _ ⟨hx.1,hx.2.trans_lt hs.2⟩) hf
  exact hslide.choose h.1 (hs.2.trans_le ht) hc

end Chambers.Sct.Base
