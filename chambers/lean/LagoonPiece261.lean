import LagoonRise261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet.Straight
open Chambers.Sct.Inlet.Hit (Y Q)
variable {a:Sheet} {z:ℝ→Plane} {r:ℝ} (h:a.Straight)
include h
omit h in
theorem above (hk:Guard (a.F 0) K):∀p∈closure (Wheel.inner K),0<Y p:=by
  apply hk.divisor Y (by unfold Y;fun_prop) (e:= -1) (by norm_num) _ (v:=(1,0)) (by simp)
  · simp [Y]
  intro p hp
  have hd:HasFDerivAt Y (ContinuousLinearMap.snd ℝ ℝ ℝ) p:=(hasFDerivAt_snd).const_add 1
  rw [hd.fderiv]
  change (-1:ℝ)*(vel (a.F 0) p).2<0
  rw [a.transverse]
  change (-1:ℝ)*(1-(1-p.1)*Y p)<0
  rw [hp];norm_num

theorem piece (hc:Continuous z) (hr:0<r)
    (hm:∀t∈Ioo 0 r,∃k>(0:ℝ),HasDerivAt z (k • vel (a.F 0) (z t)) t)
    (hv:∀t∈Ioo 0 r,a.drift (z t)≠0):
    ∃u∈Ioc 0 r,∀t∈Ioo 0 u,a.wall (z t)≠0 ∨ ∀ᶠ s in 𝓝 t,a.wall (z s)=0:=by
  let N:=fun t=>a.wall (z t)^2
  have hn:Continuous N:=by unfold N wall;fun_prop
  have hd:Continuous (fun t=>a.drift (z t)):=by unfold drift;fun_prop
  have hrate (t:ℝ) (ht:t∈interior (Icc 0 r)):∃k>(0:ℝ),HasDerivAt N (k*a.drift (z t)*N t) t:=by
    rw [interior_Icc] at ht
    obtain ⟨k,hk,h⟩:=hm _ ht
    refine ⟨2*k,mul_pos two_pos hk,((Straight.dN ‹a.Straight› h).fun_pow 2).congr_deriv ?_⟩
    simp [N,comp_apply];ring
  have hdiff:DifferentiableOn ℝ N (interior (Icc 0 r)):=fun t ht=>(hrate _ ht).choose_spec.2.differentiableAt.differentiableWithinAt
  have h0 (u:ℝ) (hu:u∈Ioc 0 r) (he:∀s∈Ioo 0 u,N s≤0):∃u∈Ioc 0 r,∀t∈Ioo 0 u,a.wall (z t)≠0 ∨ ∀ᶠ s in 𝓝 t,a.wall (z s)=0:=by
    refine ⟨u,hu,fun _ ht=>.inr ?_⟩
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact sq_eq_zero_iff.mp (le_antisymm (he _ hs) (sq_nonneg _))
  by_cases he:∃t∈Ioo 0 r,a.drift (z t)<0
  · obtain ⟨t,ht,he⟩:=he
    have hd' (s:ℝ) (hs:s∈Ioo 0 r):a.drift (z s)≤0:=by
      by_contra! hu
      obtain ⟨v,hv',e⟩:=isPreconnected_Ioo.intermediate_value ht hs hd.continuousOn ⟨he.le,hu.le⟩
      exact hv _ hv' e
    have ha:AntitoneOn N (Icc 0 r):=by
      apply antitoneOn_of_deriv_nonpos (convex_Icc ..) hn.continuousOn hdiff
      intro t ht
      obtain ⟨k,hk,hh⟩:=hrate _ ht
      rw [hh.deriv]
      rw [interior_Icc] at ht
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hk.le (hd' _ ht)) (sq_nonneg _)
    by_cases hh:∃s∈Ioo 0 r,0<N s
    · obtain ⟨s,hs,hh⟩:=hh
      refine ⟨s,⟨hs.1,hs.2.le⟩,fun u hu=>.inl ?_⟩
      have hj:=hh.trans_le (ha ⟨hu.1.le,hu.2.le.trans hs.2.le⟩ ⟨hs.1.le,hs.2.le⟩ hu.2.le)
      intro hz; simp [N,hz] at hj
    push Not at hh;exact h0 r ⟨hr,le_rfl⟩ hh
  push Not at he
  have ha:MonotoneOn N (Icc 0 r):=by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..) hn.continuousOn hdiff
    intro t ht
    obtain ⟨k,hk,hh⟩:=hrate _ ht
    rw [hh.deriv]
    rw [interior_Icc] at ht
    exact mul_nonneg (mul_nonneg hk.le (he _ ht)) (sq_nonneg _)
  by_cases hh:∃s∈Ioo 0 r,a.wall (z s)=0
  · obtain ⟨s,hs,hh⟩:=hh
    apply h0 s ⟨hs.1,hs.2.le⟩
    intro t ht
    exact (ha ⟨ht.1.le,ht.2.le.trans hs.2.le⟩ ⟨hs.1.le,hs.2.le⟩ ht.2.le).trans_eq (by simp [N,hh])
  push Not at hh;exact ⟨r,⟨hr,le_rfl⟩,fun t ht=>.inl (hh t ht)⟩
end Sheet.Straight
end Chambers.Sct.Inlet
