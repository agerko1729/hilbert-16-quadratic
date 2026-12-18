import Wheel261

open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Wheel

variable {u : ℝ → ℝ} {a b t : ℝ}

theorem rising_sign (hd : 0 < deriv u t) (h₀ : u t = 0) :
    (∀ᶠ s in 𝓝[>] t, 0 < u s) ∧ (∀ᶠ s in 𝓝[<] t, u s < 0) := by
  have h := eventually_nhdsWithin_sign_eq_of_deriv_pos hd h₀
  constructor
  · filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs hs'
    rw [sign_pos (sub_pos.mpr (show t<s from hs'))] at hs
    exact sign_eq_one_iff.mp hs
  · filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs hs'
    rw [sign_neg (sub_neg.mpr (show s<t from hs'))] at hs
    exact sign_eq_neg_one_iff.mp hs

theorem forbidden_down (hc : Continuous u) (hab : a < b) (ha : 0 < u a) (hb : u b < 0)
    (h : ∀ t ∈ Icc a b, u t = 0 → 0 < deriv u t ∨
      (deriv u t = 0 ∧ deriv (deriv u) t ≠ 0)) : False := by
  let D := {t | u t < 0}
  have hcl : closure D ⊆ {t | u t ≤ 0} := closure_minimal
    (fun t ht => (show u t < 0 from ht).le) (isClosed_le hc continuous_const)
  obtain ⟨t,⟨ht,hm⟩,hl⟩ :=
    (isCompact_Icc.inter_right (isClosed_closure (s:=D))).exists_isLeast
      (show (Icc a b ∩ closure D).Nonempty from ⟨b,⟨hab.le,le_rfl⟩,subset_closure hb⟩)
  have ht₀ : u t ≤ 0 := hcl hm
  have hat : a < t := lt_of_le_of_ne ht.1 (by rintro rfl; exact ha.not_ge ht₀)
  have hs : ∀ᶠ s in 𝓝[<] t, 0 ≤ u s := by
    filter_upwards [Ioo_mem_nhdsLT hat] with s hs
    exact le_of_not_gt fun he => hs.2.not_ge (hl ⟨⟨hs.1.le,hs.2.le.trans ht.2⟩,subset_closure he⟩)
  have hz : u t = 0 := ht₀.antisymm
    (ge_of_tendsto (hc.continuousAt.continuousWithinAt.tendsto (s:=Iio t)) hs)
  rcases h t ht hz with hv|⟨hd,hv⟩
  · obtain ⟨s,hs₁,hs₂⟩ := (hs.and (rising_sign hv hz).2).exists
    exact hs₂.not_ge hs₁
  rcases lt_or_gt_of_ne hv with hv|hv
  · have hmax := isLocalMax_of_deriv_deriv_neg hv hd hc.continuousAt
    have ht' : ∀ᶠ s in 𝓝[<] t, u s = 0 := by
      filter_upwards [hs,hmax.filter_mono nhdsWithin_le_nhds] with s hs₁ hs₂
      exact (hs₂.trans_eq hz).antisymm hs₁
    obtain ⟨r,hr,he⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp ht'
    obtain ⟨s,hs₁,hs₂⟩ := exists_between (max_lt hr hat)
    have hs₃ : s ∈ Ioo r t := ⟨(le_max_left _ _).trans_lt hs₁,hs₂⟩
    have he' : u =ᶠ[𝓝 s] fun _ => 0 := mem_of_superset (isOpen_Ioo.mem_nhds hs₃) he
    have h₁ : deriv u s = 0 := by simpa using he'.deriv_eq
    have h₂ : deriv (deriv u) s = 0 := by simpa using he'.deriv.deriv_eq
    have hh := h s ⟨(le_max_right _ _).trans hs₁.le,hs₂.le.trans ht.2⟩ (he hs₃)
    simp [h₁,h₂] at hh
  · have hmin := isLocalMin_of_deriv_deriv_pos hv hd hc.continuousAt
    obtain ⟨s,hs₁,hs₂⟩ := mem_closure_iff_nhds.mp hm _ hmin
    exact (show u s < 0 from hs₂).not_ge (hz.symm.trans_le hs₁)

end Chambers.Wheel
