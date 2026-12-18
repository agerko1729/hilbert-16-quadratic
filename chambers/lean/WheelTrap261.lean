import WheelGap261

/-!
# Positive motion stays inside a guard

At a regular point of the inner boundary the comparison equation
prevents escape. Arrival at a common zero is excluded by uniqueness.
-/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f g : Coeff} {K : Set Plane} {z : ℝ → Space} {p : Plane} {s t : ℝ}

theorem affine_cont (hz : Trajectory f z) (hw : 0 < (z s).2) : Continuous (affine ∘ z) :=
  continuous_iff_continuousAt.mpr (fun t => (hz.affine_rate (hz.height_pos hw t).ne').continuousAt)

theorem Guard.patched (h : Guard g K) (hw : 0 < (z t).2) (hp : affine (z t) ∈ rim K)
    (hm : vel g (affine (z t)) ≠ 0) : ∃ B : Face, B.patch h z t := by
  let B : Face := ⟨affine (z t),h.nonzero hp.1⟩
  have he : affine (z t) = B.e := rfl
  refine ⟨B,hw,by rw [he,B.x_mid]; norm_num,?_⟩
  rw [he,B.u_mid,Face.boundary,B.starts h hp,B.mid]
  exact (h.moving hp).resolve_right hm

theorem Guard.rim_invariant (h : Guard f K) (hz : Trajectory f z)
    (hw : 0 < (z s).2) (hp : affine (z s) ∈ rim K) : ∀ t, affine (z t) ∈ rim K := by
  let S := (affine ∘ z) ⁻¹' rim K
  have hc : IsClosed S := h.compact_rim.isClosed.preimage (affine_cont hz hw)
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have hw' := hz.height_pos hw t
    obtain ⟨B,hB⟩ := h.patched hw' ht (hz.affine_moving hw'.ne')
    obtain ⟨a,b,hab,hb⟩ := mem_nhds_iff_exists_Ioo_subset.mp (B.patch_open h hz hB)
    have he : B.gap h z t = 0 := sub_eq_zero.mpr ((B.is_rim h hB.2.1).mp ht)
    filter_upwards [isOpen_Ioo.mem_nhds hab] with u hu
    apply (B.is_rim h (hb hu).2.1).mpr
    apply sub_eq_zero.mp
    rcases le_total t u with h₁|h₁
    · exact (B.stays_zero h hz h₁ fun w hw => hb ⟨hab.1.trans_le hw.1,hw.2.trans_lt hu.2⟩).mp he
    · exact (B.stays_zero h hz h₁ fun w hw => hb ⟨hu.1.trans_le hw.1,hw.2.trans_lt hab.2⟩).mpr he
  have he : S = univ := IsClopen.eq_univ ⟨hc,ho⟩ ⟨s,hp⟩
  intro t
  change t ∈ S
  rw [he]; exact mem_univ _

theorem Guard.rim_through (h : Guard f K) (hp : p ∈ rim K) (hm : vel f p ≠ 0) :
    localArc f (rim K) p := by
  obtain ⟨z,hz,hw,hp',_⟩ := h.through p hp.1 hm
  exact ⟨z,hz,hw,hp',h.rim_invariant hz hw (hp'.symm ▸ hp)⟩

theorem Guard.trap (h : Guard g K) (hf : Rotor f) (hin : Inward f g)
    (hzero : zeros g ⊆ zeros f) (hz : Trajectory f z)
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
  have hne : vel g (affine (z v)) ≠ 0 := fun h' => hz.affine_moving hw'.ne' (hzero h')
  obtain ⟨B,hB⟩ := h.patched hw' hd hne
  obtain ⟨a,b,hab,hb⟩ := mem_nhds_iff_exists_Ioo_subset.mp (B.patch_open h hz hB)
  obtain ⟨u,hu,hu'⟩ := exists_between (max_lt hs hab.1)
  have hu₀ : s < u := (le_max_left _ _).trans_lt hu
  have hu₁ : a < u := (le_max_right _ _).trans_lt hu
  have hv' : B.gap h z v = 0 := sub_eq_zero.mpr ((B.is_rim h hB.2.1).mp hd)
  have hu'₀ : B.gap h z u < 0 := sub_neg.mpr
    ((B.inside h (hb ⟨hu₁,hu'.trans hab.2⟩).2.1).mp (hprior _ ⟨hu₀.le,hu'⟩))
  exact (B.stays_neg h hf hin hz hu'.le
    (fun w hw => hb ⟨hu₁.trans_le hw.1,hw.2.trans_lt hab.2⟩) hu'₀).ne hv'

theorem Guard.spin_up (h : Guard g K) (hf : Rotor f) (hin : Inward f g)
    (hz : Trajectory f z) (hw : 0 < (z t).2) (hp : affine (z t) ∈ inner K)
    (he : spin f (affine (z t)) = 0) :
    0 < deriv (fun u => spin f (affine (z u))) t := by
  have hmov := hz.affine_moving hw.ne'
  have hn : affine (z t) ≠ 0 := fun he => hmov (he.symm ▸ hf.base)
  have hg := h.positive hp hn
  obtain ⟨r,hr⟩ := Equator.proportional hn he
  have hv : r ≠ 0 := by rintro rfl; exact hmov (by simpa using hr)
  have ht := hin (affine (z t))
  rw [hr,wedge_scale₂,wedge_flip] at ht
  have hk : r < 0 := by
    rcases lt_or_gt_of_ne hv with hk|hk
    · exact hk
    exact ((mul_neg_of_pos_of_neg hk (neg_neg_of_pos hg)).not_ge ht).elim
  rw [(spin_d hf hz hw he hr).deriv]
  exact neg_pos.mpr (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hw hk) (hf.rot _ hn))

theorem Guard.rotates (h : Guard g K) (hf : Rotor f) (hin : Inward f g)
    (hzero : zeros g ⊆ zeros f) (hz : Trajectory f z)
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
  exact h.spin_up hf hin hz (hz.height_pos hw u) (h.trap hf hin hzero hz hw hp hu.1) he

end Chambers.Wheel
