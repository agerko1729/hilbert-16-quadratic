import PartialTurn261

/-! Reverse trapping on a guard when the compared trajectories
avoid the moving vertices. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f g : Coeff} {K : Set Plane} {z : ℝ → Space} {s t : ℝ}

namespace Face
variable (B : Face) {a b : ℝ}

theorem residual_back (h : Guard g K) (hf : Rotor f) (hin : PartialTurn g f K)
    {r : ℝ} (hr : 0 < spin g (B.boundary h r)) :
    B.slopeAt h r*B.angular f (B.radius h r) r ≤ B.radius h r*B.growth f (B.radius h r) r := by
  have hp := B.pos h r
  have hs := B.positive h.toRotor _ _ hr
  have he := B.inward h.toRotor hf hp (hin (B.boundary h r) (Guard.rim_closure (B.mem h r)))
  rw [slopeAt,div_mul_eq_mul_div,div_le_iff₀ hs]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left he hp.le

theorem stays_neg_back (h : Guard g K) (hf : Rotor f) (hin : PartialTurn g f K) (hz : Trajectory f z)
    (hab : a ≤ b) (hp : ∀ t ∈ Icc a b, B.patch h z t) (ha : B.gap h z b < 0) :
    B.gap h z a < 0 := by
  obtain ⟨k,hk,he⟩ := weighted (v:=-(B.gap h z)) hab
    (fun t ht => (B.coeff_cont h hz (hp t ht)).continuousWithinAt) (by
      intro t ht
      have hw := hp t ht
      refine ⟨_,(B.gap_rate h hf hz hw).neg,?_⟩
      have hx := mul_nonneg hw.1.le (sub_nonneg.mpr (B.residual_back h hf hin hw.2.2))
      simp only [Pi.neg_apply]
      linarith only [hx])
  exact neg_pos.mp (pos_of_mul_pos_right ((neg_pos.mpr ha).trans_le he) hk.le)

end Face

theorem Guard.trap_back (h : Guard g K) (hf : Rotor f) (hin : PartialTurn g f K)
    (hzero : Avoid g z) (hz : Trajectory f z)
    (hw : 0 < (z t).2) (hp : affine (z t) ∈ inner K) (hst : s ≤ t) :
    affine (z s) ∈ inner K := by
  by_contra ht
  let T := Icc s t ∩ ((affine ∘ z) ⁻¹' (inner K)ᶜ)
  have hc := affine_cont hz hw
  have hT : IsCompact T := isCompact_Icc.inter_right ((inner_open h.finiteSize.isClosed).isClosed_compl.preimage hc)
  obtain ⟨v,⟨hv,he⟩,hm⟩ := hT.exists_isGreatest ⟨s,⟨le_rfl,hst⟩,ht⟩
  have hs : v < t := lt_of_le_of_ne hv.2 (by rintro rfl; exact he hp)
  have hprior (u : ℝ) (hu : u ∈ Ioc v t) : affine (z u) ∈ inner K := by
    by_contra ht
    exact hu.1.not_ge (hm ⟨⟨hv.1.trans hu.1.le,hu.2⟩,ht⟩)
  have hj : affine (z v) ∈ closure (inner K) := by
    apply isClosed_closure.mem_of_tendsto ((hc.tendsto v).mono_left (nhdsWithin_le_nhds (s:=Ioi v)))
    filter_upwards [Ioo_mem_nhdsGT hs] with u hu
    exact subset_closure (hprior _ ⟨hu.1,hu.2.le⟩)
  have hd := (h.closure_cases hj).resolve_left he
  have hw' := hz.height_pos hw v
  have hne : vel g (affine (z v)) ≠ 0 := hzero v
  obtain ⟨B,hB⟩ := h.patched hw' hd hne
  obtain ⟨a,b,hab,hb⟩ := mem_nhds_iff_exists_Ioo_subset.mp (B.patch_open h hz hB)
  obtain ⟨u,hu,hu'⟩ := exists_between (lt_min hs hab.2)
  have hu₀ := hu'.trans_le (min_le_left _ _)
  have hu₁ := hu'.trans_le (min_le_right _ _)
  have hv' : B.gap h z v = 0 := sub_eq_zero.mpr ((B.is_rim h hB.2.1).mp hd)
  have hu'₀ : B.gap h z u < 0 := sub_neg.mpr
    ((B.inside h (hb ⟨hab.1.trans hu,hu₁⟩).2.1).mp (hprior _ ⟨hu,hu₀.le⟩))
  exact (B.stays_neg_back h hf hin hz hu.le
    (fun w hw => hb ⟨hab.1.trans_le hw.1,hw.2.trans_lt hu₁⟩) hu'₀).ne hv'
end Chambers.Wheel
