import PivotCompare261

/-! The guard comparison with inward motion only required on the
closed interior and with trajectories chosen to avoid moving knots. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f g : Coeff} {K : Set Plane} {z : ℝ → Space} {s t : ℝ}

def PartialTurn (f g : Coeff) (K : Set Plane) :=
  ∀ p ∈ closure (inner K), 0 ≤ wedge (vel g p) (vel f p)
def Avoid (g : Coeff) (z : ℝ → Space) := ∀ t, vel g (affine (z t)) ≠ 0

namespace Face
variable (B : Face) {a b : ℝ}

theorem residual_within (h : Guard g K) (hf : Rotor f) (hin : PartialTurn f g K)
    {r : ℝ} (hr : 0 < spin g (B.boundary h r)) :
    B.radius h r*B.growth f (B.radius h r) r ≤ B.slopeAt h r*B.angular f (B.radius h r) r := by
  have hp := B.pos h r
  have hs := B.positive h.toRotor _ _ hr
  have he := B.inward hf h.toRotor hp (hin (B.boundary h r) (Guard.rim_closure (B.mem h r)))
  rw [slopeAt,div_mul_eq_mul_div,le_div_iff₀ hs]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left he hp.le

theorem stays_neg_within (h : Guard g K) (hf : Rotor f) (hin : PartialTurn f g K) (hz : Trajectory f z)
    (hab : a ≤ b) (hp : ∀ t ∈ Icc a b, B.patch h z t) (ha : B.gap h z a < 0) :
    B.gap h z b < 0 := by
  obtain ⟨k,hk,he⟩ := weighted (v:=B.gap h z) hab
    (fun t ht => (B.coeff_cont h hz (hp t ht)).continuousWithinAt) (by
      intro t ht
      have hw := hp t ht
      refine ⟨_,B.gap_rate h hf hz hw,add_le_of_nonpos_right ?_⟩
      exact mul_nonpos_of_nonneg_of_nonpos hw.1.le (sub_nonpos.mpr (B.residual_within h hf hin hw.2.2)))
  exact he.trans_lt (mul_neg_of_pos_of_neg hk ha)

end Face

theorem Guard.trap_within (h : Guard g K) (hf : Rotor f) (hin : PartialTurn f g K)
    (hzero : Avoid g z) (hz : Trajectory f z)
    (hw : 0 < (z s).2) (hp : affine (z s) ∈ inner K) (hst : s ≤ t) :
    affine (z t) ∈ inner K := by
  by_contra ht
  let T := Icc s t ∩ ((affine ∘ z) ⁻¹' (inner K)ᶜ)
  have hc := affine_cont hz hw
  have hT : IsCompact T := isCompact_Icc.inter_right ((inner_open h.finiteSize.isClosed).isClosed_compl.preimage hc)
  obtain ⟨v,⟨hv,he⟩,hm⟩ := hT.exists_isLeast ⟨t,⟨hst,le_rfl⟩,ht⟩
  have hs : s < v := lt_of_le_of_ne hv.1 (by rintro rfl; exact he hp)
  have hprior (u : ℝ) (hu : u ∈ Ico s v) : affine (z u) ∈ inner K := by
    by_contra ht
    exact hu.2.not_ge (hm ⟨⟨hu.1,hu.2.le.trans hv.2⟩,ht⟩)
  have hj : affine (z v) ∈ closure (inner K) := by
    apply isClosed_closure.mem_of_tendsto ((hc.tendsto v).mono_left (nhdsWithin_le_nhds (s:=Iio v)))
    filter_upwards [Ioo_mem_nhdsLT hs] with u hu
    exact subset_closure (hprior _ ⟨hu.1.le,hu.2⟩)
  have hd := (h.closure_cases hj).resolve_left he
  have hw' := hz.height_pos hw v
  have hne : vel g (affine (z v)) ≠ 0 := hzero v
  obtain ⟨B,hB⟩ := h.patched hw' hd hne
  obtain ⟨a,b,hab,hb⟩ := mem_nhds_iff_exists_Ioo_subset.mp (B.patch_open h hz hB)
  obtain ⟨u,hu,hu'⟩ := exists_between (max_lt hs hab.1)
  have hu₀ : s < u := (le_max_left _ _).trans_lt hu
  have hu₁ : a < u := (le_max_right _ _).trans_lt hu
  have hv' : B.gap h z v = 0 := sub_eq_zero.mpr ((B.is_rim h hB.2.1).mp hd)
  have hu'₀ : B.gap h z u < 0 := sub_neg.mpr
    ((B.inside h (hb ⟨hu₁,hu'.trans hab.2⟩).2.1).mp (hprior _ ⟨hu₀.le,hu'⟩))
  exact (B.stays_neg_within h hf hin hz hu'.le
    (fun w hw => hb ⟨hu₁.trans_le hw.1,hw.2.trans_lt hab.2⟩) hu'₀).ne hv'

theorem Guard.spin_up_within (h : Guard g K) (hf : Rotor f) (hin : PartialTurn f g K)
    (hz : Trajectory f z) (hw : 0 < (z t).2) (hp : affine (z t) ∈ inner K)
    (he : spin f (affine (z t)) = 0) :
    0 < deriv (fun u => spin f (affine (z u))) t := by
  have hmov := hz.affine_moving hw.ne'
  have hn : affine (z t) ≠ 0 := fun he => hmov (he.symm ▸ hf.base)
  have hg := h.positive hp hn
  obtain ⟨r,hr⟩ := Equator.proportional hn he
  have hv : r ≠ 0 := by rintro rfl; exact hmov (by simpa using hr)
  have ht := hin (affine (z t)) (subset_closure hp)
  rw [hr,wedge_scale₂,wedge_flip] at ht
  have hk : r < 0 := by
    rcases lt_or_gt_of_ne hv with hk|hk
    · exact hk
    exact ((mul_neg_of_pos_of_neg hk (neg_neg_of_pos hg)).not_ge ht).elim
  rw [(spin_d hf hz hw he hr).deriv]
  exact neg_pos.mpr (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hw hk) (hf.rot _ hn))

theorem Guard.rotates_within (h : Guard g K) (hf : Rotor f) (hin : PartialTurn f g K)
    (hzero : Avoid g z) (hz : Trajectory f z)
    (hw : 0 < (z s).2) (hp : affine (z s) ∈ inner K)
    (ha : 0 < spin f (affine (z s))) (hst : s ≤ t) :
    0 < spin f (affine (z t)) := by
  rcases hst.eq_or_lt with rfl|hst
  · exact ha
  let A := fun u => spin f (affine (z u))
  have hd : Differentiable ℝ A := by
    have hh : Differentiable ℝ (spin f) := by unfold spin vel hom wedge; fun_prop
    intro u; exact hh.differentiableAt.comp u (hz.affine_rate (hz.height_pos hw u).ne').differentiableAt
  apply FourCycles.Excursion.upcross (f:=A) hst (fun t _ => hd t) _ ha.le
  intro u hu he
  exact h.spin_up_within hf hin hz (hz.height_pos hw u) (h.trap_within hf hin hzero hz hw hp hu.1) he

end Chambers.Wheel
