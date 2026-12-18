import NoDown261

/-! A radial boundary in the hyperbola chart has a single
extreme ordinate on each side of the marked ordinate.
At stationary boundary points no smoothness is assumed. -/
open Function Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Wheel

structure Elevation (R : ℝ → ℝ) (A w d : ℝ) : Prop where
  cont : Continuous R
  positive : ∀ t, 0<R t
  center : 0<A
  tilt : w<0
  tail : ∀ c, 0<c → ∀ t, ∃ s<t, R s<c
  rate : ∀ t, w-(A+d*R t)*t≠0 → ∃ k>0, HasDerivAt R (k*(w-(A+d*R t)*t)) t

namespace Elevation
variable {R : ℝ → ℝ} {A w d : ℝ} (h : Elevation R A w d)
include h

theorem away (t : ℝ) : 0<A+d*R t := by
  rcases lt_or_ge d 0 with hd | hd
  swap
  · exact add_pos_of_pos_of_nonneg h.center (mul_nonneg hd (h.positive t).le)
  let u := fun t => A+d*R t
  have hu : Continuous u := continuous_const.add (continuous_const.mul h.cont)
  have hg (s) (hs : u s=0) : 0<deriv u s := by
    have hn : w-(A+d*R s)*s<0 := by rw [show A+d*R s=0 from hs]; simpa using h.tilt
    obtain ⟨k,hk,hs⟩ := h.rate _ hn.ne
    rw [show deriv u s=d*(k*(w-(A+d*R s)*s)) from ((hs.const_mul d).const_add A).deriv]
    exact mul_pos_of_neg_of_neg hd (mul_neg_of_pos_of_neg hk hn)
  have hn (t) : 0 ≤ u t := by
    obtain ⟨s,hs,hh⟩ := h.tail _ (div_pos h.center (neg_pos.mpr hd)) t
    have hp : 0 < u s := by unfold u; linarith [(lt_div_iff₀ (neg_pos.mpr hd)).mp hh]
    exact le_of_not_gt (fun ht => forbidden_down hu hs hp ht (fun x _ hx => .inl (hg x hx)))
  refine lt_of_le_of_ne (hn t) (fun he => ?_)
  obtain ⟨s,hs⟩ := (rising_sign (hg t he.symm) he.symm).2.exists
  exact hs.not_ge (hn s)

theorem flat {t : ℝ} (hz : deriv R t=0) : w=(A+d*R t)*t := by
  by_contra hn
  obtain ⟨k,hk,hr⟩ := h.rate t (sub_ne_zero.mpr hn)
  rw [hr.deriv] at hz
  exact mul_ne_zero hk.ne' (sub_ne_zero.mpr hn) hz

theorem no_min (t : ℝ) : ¬IsLocalMin R t := by
  intro ht
  have he := h.flat ht.deriv_eq_zero
  have hn : t<0 := neg_of_mul_neg_right (he ▸ h.tilt) (h.away t).le
  obtain ⟨a,b,⟨ha,hb⟩,hv⟩ := mem_nhds_iff_exists_Ioo_subset.mp ht
  have hp (s) (hs : s ∈ Ioo a b) : R t ≤ R s := hv hs
  rcases le_total 0 d with hd|hd
  · obtain ⟨u,hu,hu'⟩ := exists_between ha
    have hm : StrictMonoOn R (Icc u t) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) h.cont.continuousOn
      intro s hs
      rw [interior_Icc] at hs
      have hk : A+d*R t ≤ A+d*R s := by gcongr;exact hp s ⟨hu.trans hs.1,hs.2.trans hb⟩
      have hv : 0<w-(A+d*R s)*s := sub_pos.mpr ((mul_lt_mul_of_pos_left hs.2 (h.away s)).trans_le
        ((mul_le_mul_of_nonpos_right hk hn.le).trans_eq he.symm))
      obtain ⟨k,hk,hr⟩ := h.rate s hv.ne'
      rw [hr.deriv];exact mul_pos hk hv
    exact (hm (left_mem_Icc.mpr hu'.le) (right_mem_Icc.mpr hu'.le) hu').not_ge (hp u ⟨hu,hu'.trans hb⟩)
  obtain ⟨u,hu,hu'⟩ := exists_between hb
  have hm : StrictAntiOn R (Icc t u) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) h.cont.continuousOn
    intro s hs
    rw [interior_Icc] at hs
    have hk : A+d*R s ≤ A+d*R t := by
      linarith [mul_le_mul_of_nonpos_left (hp s ⟨ha.trans hs.1,hs.2.trans hu'⟩) hd]
    have hv : w-(A+d*R s)*s<0 := sub_neg.mpr ((he.le.trans
      (mul_le_mul_of_nonpos_right hk hn.le)).trans_lt (mul_lt_mul_of_pos_left hs.1 (h.away s)))
    obtain ⟨k,hk,hr⟩ := h.rate s hv.ne
    rw [hr.deriv];exact mul_neg_of_pos_of_neg hk hv
  exact (hm (left_mem_Icc.mpr hu.le) (right_mem_Icc.mpr hu.le) hu).not_ge (hp u ⟨ha.trans hu,hu'⟩)

theorem convexity {a b t : ℝ} (h₁ : a<t) (h₂ : t<b) : min (R a) (R b)<R t := by
  by_contra! hn
  obtain ⟨x,hx,hh⟩ := isCompact_Icc.exists_isMinOn ⟨t,h₁.le,h₂.le⟩ h.cont.continuousOn
  rcases eq_or_lt_of_le (show R x≤R t from hh ⟨h₁.le,h₂.le⟩) with he|he
  · exact h.no_min t (Filter.mem_of_superset (Icc_mem_nhds h₁ h₂) (fun _ hs => he.symm.le.trans (hh hs)))
  have hxa : a<x := lt_of_le_of_ne hx.1 (by rintro rfl;exact he.not_ge (hn.trans (min_le_left _ _)))
  have hxb : x<b := lt_of_le_of_ne hx.2 (by rintro rfl;exact he.not_ge (hn.trans (min_le_right _ _)))
  exact h.no_min _ (hh.isLocalMin (Icc_mem_nhds hxa hxb))

theorem slopes {b : ℝ} (hb : ∀ r, R r ≤ R b) : StrictMonoOn R (Iic b) ∧ StrictAntiOn R (Ici b) := by
  have uniq (t) (ht : t≠b) : R t<R b := by
    refine lt_of_le_of_ne (hb t) (fun he => ?_)
    have hx : IsLocalMax R t := Eventually.of_forall fun s => (hb s).trans_eq he.symm
    have hy : IsLocalMax R b := Eventually.of_forall hb
    have ha := h.flat hx.deriv_eq_zero
    rw [he,h.flat hy.deriv_eq_zero] at ha
    exact ht (mul_left_cancel₀ (h.away _).ne' ha.symm)
  constructor
  · intro x hx y hy hlt
    rcases eq_or_lt_of_le (show y≤b from hy) with rfl|hy
    · exact uniq x hlt.ne
    simpa only [min_eq_left (hb x)] using h.convexity hlt hy
  intro x hx y hy hlt
  rcases eq_or_lt_of_le (show b≤x from hx) with rfl|hx
  · exact uniq y hlt.ne'
  simpa only [min_eq_right (hb y)] using h.convexity hx hlt

end Elevation
end Chambers.Wheel
