import WheelCarrier261

/-! Compact carriers and marked angular directions transform
covariantly under a common affine change and time reversal. -/
open Set Filter Function
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine Chambers.Projective
variable {f g : Coeff} {M : Matrix2} {u p : Plane} {K : Set Plane} {z : ℝ → Space}

def place (M : Matrix2) (u p : Plane) := act M p+u

theorem motion_place (h : Pushes M u f g) (hz : Trajectory f z) (hw : 0 < (z 0).2) :
    ∃ y : ℝ → Space, ∃ e : ℝ ≃o ℝ, Trajectory g y ∧ e 0 = 0 ∧ 0 < (y 0).2 ∧
      ∀ t, affine (y (e t)) = place M u (affine (z t)) := by
  let B := project (extFrame M u)
  let H := h.orbital
  let R := H.speed hz
  let y := (B ∘ z) ∘ R.iso.symm
  have hy : Trajectory g y := H.motion hz R
  have he (t : ℝ) : y (R.iso t) = B (z t) := by simp [y]
  refine ⟨y,R.iso,hy,R.zero,?_,?_⟩
  · rw [show y 0 = B (z 0) from (congrArg y R.zero.symm).trans (he 0)]
    exact mul_pos (inv_pos.mpr (rate_pos (ext_left M u h.nonsingular).injective (disk_ne (hz.mem 0)))) hw
  intro t
  rw [he]
  exact project_affine h.nonsingular _ (hz.height_pos hw t).ne'

theorem Carrier.push (h : Carrier f K) (hm : Pushes M u f g) : Carrier g (place M u '' K) := by
  have hc : Continuous (place M u) := by unfold place act; fun_prop
  have hp (x : Plane) : vel g (place M u x) = 0 ↔ vel f x = 0 := frame_zeros hm x
  refine ⟨h.size.image hc,?_,?_,?_⟩
  · rintro _ ⟨s,hs,rfl⟩ hv
    rw [place,(hm.eigenvalues _).2]
    exact h.knots _ hs ((hp _).mp hv)
  · rintro _ ⟨s,hs,rfl⟩ hv
    obtain ⟨z,hz,hw,h₀,hK⟩ := h.arc _ hs (mt (hp _).mpr hv)
    obtain ⟨y,e,hy,he,hw',hg⟩ := motion_place hm hz hw
    refine ⟨y,hy,hw',?_,?_⟩
    · rw [←he,hg,h₀]
    intro t
    obtain ⟨t,rfl⟩ := e.surjective t
    exact ⟨_,hK t,(hg t).symm⟩
  rintro L hL hk hd ⟨⟨_,⟨s,hs,rfl⟩,hs'⟩,_,⟨t,ht,rfl⟩,ht'⟩
  have hn : noKnots f K (L ∘ place M u) := fun x hx hv =>
    hk _ (mem_image_of_mem _ hx) ((hp _).mpr hv)
  apply h.returns _ (hL.comp hc) hn _ ⟨⟨s,hs,hs'⟩,t,ht,ht'⟩
  intro z hz hw hK a b hab ha
  obtain ⟨y,e,hy,_,hw',hg⟩ := motion_place hm hz hw
  have hK' (t : ℝ) : affine (y t) ∈ place M u '' K := by
    obtain ⟨t,rfl⟩ := e.surjective t
    exact ⟨_,hK t,(hg t).symm⟩
  have hh := hd y hy hw' hK' _ _ (e.strictMono hab)
  rw [hg,hg] at hh
  exact hh ha

theorem Anchored.push (h : Anchored f p K) (hm : Pushes M u f g) :
    Anchored g (place M u p) (place M u '' K) := by
  obtain ⟨q,hq,ha⟩ := h.hit
  refine ⟨h.toCarrier.push hm,_,mem_image_of_mem _ hq,?_⟩
  rw [place,place,add_sub_add_right_eq_sub,←act_sub,hm.angular,ha,mul_zero]

theorem reverseTrack (h : Trajectory f z) : Trajectory (-f) (fun t => z (-t)) := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => -s) (-1) t := by
    simpa only [zero_sub] using reversing_clock 0 t
  have hh := h.clock (by norm_num : (-1:ℝ) ≠ 0) hd
  rw [neg_one_smul] at hh
  exact hh

theorem Carrier.neg (h : Carrier f K) : Carrier (-f) K := by
  have hp (x : Plane) : vel (-f) x = 0 ↔ vel f x = 0 := by rw [Node.neg_vel,neg_eq_zero]
  refine ⟨h.size,?_,?_,?_⟩
  · intro s hs hv; rw [Node.neg_det]; exact h.knots _ hs ((hp _).mp hv)
  · intro s hs hv
    obtain ⟨z,hz,hw,h₀,hK⟩ := h.arc _ hs (mt (hp _).mpr hv)
    exact ⟨_,reverseTrack hz,by simpa using hw,by simpa using h₀,fun t => hK (-t)⟩
  rintro L hL hk hd ⟨⟨s,hs,hs'⟩,t,ht,ht'⟩
  have hn : noKnots f K (fun x => -L x) := fun x hx hv =>
    neg_ne_zero.mpr (hk _ hx ((hp _).mpr hv))
  apply h.returns _ hL.neg hn _ ⟨⟨t,ht,neg_neg_of_pos ht'⟩,s,hs,neg_pos.mpr hs'⟩
  intro z hz hw hK a b hab ha
  have hh := hd _ (reverseTrack hz) (by simpa using hw) (fun t => hK (-t)) _ _ (neg_lt_neg hab)
  simp only [neg_neg] at hh
  exact neg_nonneg.mpr (le_of_not_gt fun hb => (neg_pos.mp ha).not_ge (hh hb))

theorem Anchored.neg (h : Anchored f p K) : Anchored (-f) p K := by
  obtain ⟨q,hq,ha⟩ := h.hit
  refine ⟨h.toCarrier.neg,q,hq,?_⟩
  rw [←neg_one_smul ℝ f,smul_ang,ha,mul_zero]

theorem Anchored.guard (h : Anchored f 0 K) (hr : Rotor f) (hd : 0 < det f 0) : Guard f K := by
  obtain ⟨q,hq,ha⟩ := h.hit
  rw [sub_zero] at ha
  have he := h.toCarrier.avoids hr.base hd
  exact of_returns hr h.size he h.arc h.returns (line_mark hr hq (fun he' => he (he' ▸ hq)) ha)

end Chambers.Wheel
