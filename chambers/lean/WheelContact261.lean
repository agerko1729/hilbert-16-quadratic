import NoDown261

/-! A continuous function with differentiable upper contacts of
continuously specified slope has that derivative. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel

def contact (R S : ℝ → ℝ) (x : ℝ) :=
  ∃ (u v : ℝ → ℝ) (d : ℝ), 0 < d ∧ u 0 = x ∧ v 0 = R x ∧
    HasDerivAt u d 0 ∧ HasDerivAt v (S x*d) 0 ∧ ∀ᶠ t in 𝓝 0, R (u t) ≤ v t

variable {R S : ℝ → ℝ} {a b x m M : ℝ}

private theorem contact.right (h : contact R S x) (hm : S x < M) (hb : x < b) :
    ∃ y ∈ Ioo x b, R y-M*y < R x-M*x := by
  obtain ⟨u,v,d,hd,hu,hv,hU,hV,hc⟩ := h
  let z := fun t => M*u t-v t-(M*x-R x)
  have h₁ : HasDerivAt z (M*d-S x*d) 0 := ((hU.const_mul M).sub hV).sub_const _
  have h₂ : 0 < deriv z 0 := by rw [h₁.deriv]; exact sub_pos.mpr (mul_lt_mul_of_pos_right hm hd)
  have h₃ := (rising_sign h₂ (by simp [z,hu,hv])).1
  have h₄ := (rising_sign ((hU.sub_const x).deriv.symm ▸ hd) (by simp [hu])).1
  have h₅ := hU.continuousAt.eventually_lt continuousAt_const (hu.trans_lt hb)
  obtain ⟨t,ha,hb,he,hh⟩ := (h₃.and (h₄.and ((h₅.and hc).filter_mono nhdsWithin_le_nhds))).exists
  exact ⟨u t,⟨sub_pos.mp hb,he⟩,by unfold z at ha; linarith only [ha,hh]⟩

private theorem contact.left (h : contact R S x) (hm : m < S x) (ha : a < x) :
    ∃ y ∈ Ioo a x, R y-m*y < R x-m*x := by
  obtain ⟨u,v,d,hd,hu,hv,hU,hV,hc⟩ := h
  let z := fun t => v t-m*u t-(R x-m*x)
  have h₁ : HasDerivAt z (S x*d-m*d) 0 := (hV.sub (hU.const_mul m)).sub_const _
  have h₂ : 0 < deriv z 0 := by rw [h₁.deriv]; exact sub_pos.mpr (mul_lt_mul_of_pos_right hm hd)
  have h₃ := (rising_sign h₂ (by simp [z,hu,hv])).2
  have h₄ := (rising_sign ((hU.sub_const x).deriv.symm ▸ hd) (by simp [hu])).2
  have h₅ := continuousAt_const.eventually_lt hU.continuousAt (ha.trans_eq hu.symm)
  obtain ⟨t,ha,hb,he,hh⟩ := (h₃.and (h₄.and ((h₅.and hc).filter_mono nhdsWithin_le_nhds))).exists
  exact ⟨u t,⟨he,sub_neg.mp hb⟩,by unfold z at ha; linarith only [ha,hh]⟩

theorem contact.bound (hc : Continuous R) (hab : a < b)
    (h : ∀ x ∈ Icc a b, contact R S x ∧ S x ∈ Ioo m M) :
    slope R a b ∈ Ioo m M := by
  have ha : a ∈ Icc a b := ⟨le_rfl,hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le,le_rfl⟩
  have hh (s : ℝ) : Continuous (fun t => R t-s*t) := hc.sub (continuous_const.mul continuous_id)
  have h₁ : R a-m*a < R b-m*b := by
    obtain ⟨r,hr,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a,ha⟩ (hh m).continuousOn
    have he : r = a := by
      by_contra he
      obtain ⟨y,hy,hy'⟩ := (h r hr).1.left (h r hr).2.1 (lt_of_le_of_ne hr.1 (Ne.symm he))
      exact hy'.not_ge (hmin ⟨hy.1.le,hy.2.le.trans hr.2⟩)
    subst r
    obtain ⟨y,hy,hy'⟩ := (h b hb).1.left (h b hb).2.1 hab
    exact (hmin ⟨hy.1.le,hy.2.le⟩).trans_lt hy'
  have h₂ : R b-M*b < R a-M*a := by
    obtain ⟨r,hr,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a,ha⟩ (hh M).continuousOn
    have he : r = b := by
      by_contra he
      obtain ⟨y,hy,hy'⟩ := (h r hr).1.right (h r hr).2.2 (lt_of_le_of_ne hr.2 he)
      exact hy'.not_ge (hmin ⟨hr.1.trans hy.1.le,hy.2.le⟩)
    subst r
    obtain ⟨y,hy,hy'⟩ := (h a ha).1.right (h a ha).2.2 hab
    exact (hmin ⟨hy.1.le,hy.2.le⟩).trans_lt hy'
  rw [slope_def_field,mem_Ioo,lt_div_iff₀ (sub_pos.mpr hab),div_lt_iff₀ (sub_pos.mpr hab)]
  constructor <;> linarith only [h₁,h₂]

theorem contact.derivative (hc : Continuous R) (hs : ContinuousAt S x)
    (h : ∀ᶠ t in 𝓝 x, contact R S t) : HasDerivAt R (S x) x := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  intro A hA
  obtain ⟨m,M,hm,hM⟩ := mem_nhds_iff_exists_Ioo_subset.mp hA
  have he := h.and (hs.preimage_mem_nhds (isOpen_Ioo.mem_nhds hm))
  obtain ⟨a,b,hab,hb⟩ := mem_nhds_iff_exists_Ioo_subset.mp he
  change ∀ᶠ t in 𝓝[≠] x, slope R x t ∈ A
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hab),self_mem_nhdsWithin]
    with t ht hn
  apply hM
  rcases lt_or_gt_of_ne (show t ≠ x from hn) with hv|hv
  · rw [slope_comm R x t]
    exact contact.bound hc hv (fun y hy => hb ⟨ht.1.trans_le hy.1,hy.2.trans_lt hab.2⟩)
  · exact contact.bound hc hv (fun y hy => hb ⟨hab.1.trans_le hy.1,hy.2.trans_lt ht.2⟩)

end Chambers.Wheel
