import SkiesMiddleProject261

/-! The explicitly controlled portion of the double-nest base,
and necessary trace and first-sign tests elsewhere. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median
open Chambers.Affine Wheel Trine
variable {w : Data} {s t : ℝ}

theorem saddle_grows (h : w.Roots) (ht : s<t) : tr (atRate w s).f w.s<tr (atRate w t).f w.s := by
  apply lt_of_mul_lt_mul_left _ h.posB.le
  rw [rate_saddle h,rate_saddle h]
  linarith only [ht]
theorem crossing (h : w.Roots) (hu : 0<test w) (ht : t∈seen w) (hp : 0≤tr (atRate w t).f w.s) : Works w := by
  by_contra hn
  obtain ⟨v,hv,hv'⟩ := ht.2.rises (at_roots h t) (mt (reuse _ _).mp hn) hu (at_pos h ht.1)
  rw [rt] at hv'
  rw [at_seen] at hv
  exact hn (works_of_seen h hu hv (hp.trans_lt (saddle_grows h hv')))

theorem near_small (h : w.Roots) (he : ell w<0) : ∀ᶠ t in 𝓝[>] (0:ℝ),t∈seen w := by
  have hs := at_roots h 0
  obtain ⟨u,hu,hh⟩ := first_mul hs (at_weak h)
  have hp : Hopf.first (atRate w 0).f (atRate w 0).q<0 := by
    rw [hh,rate_ell];exact mul_neg_of_pos_of_neg hu he
  obtain ⟨R,_,hv⟩ := Hopf.cubic hs.zn.2.1 (at_weak h) hs.marked.2.1.2 hp.ne
  have hr : Tendsto (fun t=>((atRate w t).f,w.q)) (𝓝[>] (0:ℝ)) (𝓝 ((atRate w 0).f,w.q)) :=
    (((continuous_rate h).prodMk continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [hr.eventually (hv 1 zero_lt_one),self_mem_nhdsWithin] with t hh ht
  have he := (at_roots h t).zn.2.1
  obtain ⟨G,hG,_⟩ := (hh he).2 (mul_neg_of_pos_of_neg (at_pos h ht) hp)
  exact ⟨ht,G,hG.1.1.1,hG.1.2.2,he⟩

theorem sufficient (h : w.Roots) (hu : 0<test w) (he : ell w<0) (hl : lip w≤a w) : Works w := by
  obtain ⟨t,ht⟩ := (near_small h he).exists
  apply works_of_seen h hu ht
  apply lt_of_le_of_lt _ (saddle_grows h ht.1)
  apply nonneg_of_mul_nonneg_right _ h.posB
  have hs := (at_sheet h hu).saddle_val
  exact hs.symm ▸ mul_nonneg (mul_pos h.posK (posB h)).le (sub_nonneg.mpr hl)
theorem weak_edge (h : Sheet w) (hl : a w=lip w) : L w<0 := by
  by_contra! hn
  have hg := (higher h.h h.hs hn).1
  have hp := lip_id h.h
  rw [hl,sub_self,mul_zero] at hp
  exact (mul_pos (rise_pos h.h) (sub_pos.mpr hg)).ne' hp

namespace Double
variable (h : Double w)
include h
theorem positive : 0<tr w.f w.s := by
  by_contra! hn
  have hv := (source_sign h.h h.ht (contracts h.h h.hu.le h.ht.le (.inl hn))).1
  have ht : 1<(sizes w.f w.q).2 := by rw [h.counted];norm_num
  obtain ⟨I,J,hI,hJ,he⟩ := one_lt_encard_iff.mp ht
  exact he (hv hI hJ)
theorem not_positive : ell w≤0 := by
  by_contra! hn
  let z := atRate w 0
  have hs := at_sheet h.h h.hu
  have hz : 0<ell z := hn
  have hp : NoWall z := out_weak hs.h hs.hs hs.ht (.inl hz)
  have hc := hp.clean hs
  obtain ⟨u,hu,he⟩ := first_mul hs.h hs.ht
  have hv : 0<Hopf.first z.f z.q := he.symm ▸ mul_pos hu hz
  have hh := hc.near (Hopf.cubic hc.zero hc.trace hc.positive hv.ne')
  have hr : Tendsto (fun t=>((atRate w t).f,w.q)) (𝓝[>] (0:ℝ)) (𝓝 (z.f,z.q)) :=
    (((continuous_rate h.h).prodMk continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
  have hj : ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioc 0 (rate w) := Ioc_mem_nhdsGT h.up
  obtain ⟨t,ht,ha⟩ := (hj.and (hr.eventually hh)).exists
  have he := (ha (at_roots h.h t).zn.2.1).1 (mul_pos (Median.at_pos h.h ht.1) hv)
  obtain ⟨G,hG⟩ := h.wake ht
  have hm := Return.orbit_isolated (nonneutral he.1) hG.orbit
  rw [he.2] at hm
  exact hm

end Double
end Chambers.Skies.Median