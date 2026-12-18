import WheelEnd261

/-! A stationary point on the inner graph has a successor.
Take a short arc in the positive angular direction. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine Lift Limit
variable {f : Coeff} {K : Set Plane} {q : Plane} {z : ℝ → Space}

namespace Face
variable (B : Face) (h : Guard f K)
include h

theorem x_wall (r : ℝ) : B.X (B.boundary h r) = B.radius h r := B.x_point _ _
theorem u_wall (r : ℝ) : B.u (B.boundary h r) = r := B.u_point (B.pos h r).ne' _
theorem mid_wall (hq : B.e ∈ rim K) : B.boundary h 0 = B.e := by rw [boundary,B.starts h hq,B.mid]
theorem wall_inj : Injective (B.boundary h) := LeftInverse.injective (B.u_wall h)

theorem sparse (hs : (zeros f).Finite) :
    ∀ᶠ r in 𝓝 (0:ℝ), r ≠ 0 → vel f (B.boundary h r) ≠ 0 := by
  let S := (B.boundary h) ⁻¹' zeros f
  have hS : (S \ {0}).Finite := (hs.preimage (B.wall_inj h).injOn).subset sdiff_subset
  filter_upwards [hS.isClosed.isOpen_compl.mem_nhds (x:=0) (by simp)] with r hr hn he
  exact hr ⟨he,hn⟩

theorem arc_near {t k : ℝ} (hz : Trajectory f z) (hw : 0 < (z t).2)
    (hm : ∀ s, affine (z s) ∈ rim K) (hp : affine (z t) ∈ B.boundary h '' Ioo 0 k) :
    ∀ᶠ s in 𝓝 t, affine (z s) ∈ B.boundary h '' Ioo 0 k := by
  obtain ⟨r,hr,he⟩ := hp
  have hx : 0 < B.X (affine (z t)) := by rw [←he,B.x_wall]; exact B.pos h _
  have hu : B.u (affine (z t)) ∈ Ioo 0 k := by rwa [←he,B.u_wall]
  obtain ⟨hX,hU⟩ := B.rates h.toRotor hz hw hx
  filter_upwards [continuousAt_const.eventually_lt hX.continuousAt hx,
    hU.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hu)] with s hs hs'
  change 0 < B.X (affine (z s)) at hs
  exact ⟨B.u (affine (z s)),hs',by rw [boundary,←(B.is_rim h hs).mp (hm s)]; exact (B.coords hs.ne').symm⟩

theorem arc_before {k : ℝ} (hk : 0 < k) (h₀ : vel f (B.boundary h 0) = 0)
    (hj : NoOrbit f) (hz : Trajectory f z) (hw : 0 < (z 0).2)
    (he : affine (z 0) = B.boundary h k) (hm : ∀ t, affine (z t) ∈ rim K) :
    ∀ t < 0, affine (z t) ∈ B.boundary h '' Icc 0 k := by
  let x := B.X ∘ affine ∘ z
  let u := B.u ∘ affine ∘ z
  have hx₀ : x 0 = B.radius h k := by simp [x,he,x_wall]
  have hu₀ : u 0 = k := by simp [u,he,u_wall]
  have hx : 0 < x 0 := hx₀.symm ▸ B.pos h k
  have hr : 0 < spin f (B.boundary h k) :=
    (h.moving (B.mem h k)).resolve_right (he ▸ hz.affine_moving hw.ne')
  obtain ⟨hX,hU⟩ := B.rates h.toRotor hz hw hx
  have hd : 0 < deriv (fun t => u t-k) 0 := by
    have hd' := (hU.sub_const k).deriv
    change deriv (fun t => u t-k) 0 = (z 0).2*B.angular f (x 0) (u 0) at hd'
    rw [hd',hx₀,hu₀]
    exact mul_pos hw (B.positive h.toRotor _ _ hr)
  let S := B.boundary h '' Icc 0 k
  have hS : IsClosed S := (isCompact_Icc.image (B.continuous_boundary h)).isClosed
  have hlast : ∀ᶠ t in 𝓝[<] (0:ℝ), affine (z t) ∈ S := by
    filter_upwards [(rising_sign hd (sub_eq_zero.mpr hu₀)).2,
      (continuousAt_const.eventually_lt hX.continuousAt hx).filter_mono nhdsWithin_le_nhds,
      (continuousAt_const.eventually_lt hU.continuousAt (hu₀.symm ▸ hk)).filter_mono nhdsWithin_le_nhds]
      with t ht hx' hu'
    change 0 < B.X (affine (z t)) at hx'
    exact ⟨B.u (affine (z t)),⟨hu'.le,(sub_neg.mp ht).le⟩,by
      rw [boundary,←(B.is_rim h hx').mp (hm t)]
      exact (B.coords hx'.ne').symm⟩
  intro t ht
  by_contra hn
  obtain ⟨d,hd₀,hd₁⟩ := (hlast.and (show ∀ᶠ s in 𝓝[<] (0:ℝ), s ∈ Ioo t 0 from
    Ioo_mem_nhdsLT ht)).exists
  let J := Icc t d ∩ (affine ∘ z) ⁻¹' S
  have hJ : IsCompact J := isCompact_Icc.inter_right (hS.preimage (affine_cont hz hw))
  obtain ⟨r,⟨hr₀,hr₁⟩,hmin⟩ := hJ.exists_isLeast ⟨d,⟨hd₁.1.le,le_rfl⟩,hd₀⟩
  have htr : t < r := lt_of_le_of_ne hr₀.1 (by rintro rfl; exact hn hr₁)
  obtain ⟨v,hv,hv'⟩ := hr₁
  change B.boundary h v = affine (z r) at hv'
  have hrw := hz.height_pos hw r
  have hv₀ : v ≠ 0 := by rintro rfl; exact hz.affine_moving hrw.ne' (hv' ▸ h₀)
  have hv₁ : v ≠ k := by
    intro e; rw [e,←he] at hv'
    have hh := affine_inj hz.mem (hz.height_pos hw) (hj.inj hz) hv'
    exact (hr₀.2.trans_lt hd₁.2).ne hh.symm
  have ha := B.arc_near h hz hrw hm ⟨v,⟨hv.1.lt_of_ne' hv₀,hv.2.lt_of_ne hv₁⟩,hv'⟩
  obtain ⟨a,ha₀,ha₁⟩ := ((show ∀ᶠ s in 𝓝[<] r, s ∈ Ioo t r from Ioo_mem_nhdsLT htr).and
    (ha.filter_mono nhdsWithin_le_nhds)).exists
  exact ha₀.2.not_ge (hmin ⟨⟨ha₀.1.le,ha₀.2.le.trans hr₀.2⟩,image_mono Ioo_subset_Icc_self ha₁⟩)

end Face
end Chambers.Wheel
