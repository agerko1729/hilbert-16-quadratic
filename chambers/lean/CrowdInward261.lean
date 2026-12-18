import CrowdWidth261

/-! Monotonicity of the signed pressure up to the saddle.
On either side of the damping zero one compares the
squares pointwise before taking the average. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd
open Newton (mix)
variable {w : Binest.Data} {a b x y t : ℝ}
namespace Roots
variable (h : Roots w)
include h
theorem plus_formula (ha : a∈Ioo w.A w.X) (hx : x∈Icc a w.X) :
    force w a^2*Crowd.lip w x =
      w.q*(1+w.B/x)*(-w.Y-x)*(width w a x)^2/(x-w.A)*(drive w a/(-w.Y-a))^2 := by
  rw [h.width_eq ha.1 hx.1]
  unfold force Crowd.lip Crowd.density
  have h₁ := (sub_pos.mpr (ha.1.trans_le hx.1)).ne'
  field_simp
theorem minus_formula (ha : a∈Ioo w.A w.X) (hx : x∈Icc a w.X) :
    force w a^2*Crowd.lip w x =
      w.q*bulk w x*distance w a x*(power w a/power w x)^2*(-drive w a/(a-w.A))^2 := by
  unfold force Crowd.lip Crowd.density bulk distance
  field_simp
theorem plus_le (ht : freq w≤w.P*w.X) (ha : a∈Ioo w.A w.X) (hb : b∈Ioo w.A w.X)
    (hab : a≤b) (hB : 0≤drive w b) (hx : x∈Icc a w.X) (hy : y∈Icc b w.X) (hxy : x≤y) (hd : y-b≤x-a) :
    force w b^2*Crowd.lip w y≤force w a^2*Crowd.lip w x := by
  have hq := h.lo
  have hD := h.B
  have hx' := (h.A.trans ha.1).trans_le hx.1
  have hy' := (h.A.trans hb.1).trans_le hy.1
  have hY := sub_pos.mpr (hy.2.trans_lt h.xy)
  have hX := sub_pos.mpr (hx.2.trans_lt h.xy)
  have hz := sub_pos.mpr (ha.1.trans_le hx.1)
  have hz' := sub_pos.mpr (hb.1.trans_le hy.1)
  have hv := h.width_pos hb.1 hy.1
  have hr := h.low_ratio ht hab hb.2
  have hw := h.width_le ha.1 hab hx.1 hy.1 hxy hd
  have hh := div_nonneg hB (sub_pos.mpr (hb.2.trans h.xy)).le
  rw [h.plus_formula hb hy,h.plus_formula ha hx]
  gcongr

theorem minus_le (ht : 0≤surplus w) (ha : a∈Ioo w.A w.X) (hb : b∈Ioo w.A w.X)
    (hab : a≤b) (hA : drive w a≤0) (hx : x∈Icc a w.X) (hy : y∈Icc b w.X) (hxy : x≤y) (hd : y-b≤x-a)
    (he : distance w a x≤distance w b y) :
    force w a^2*Crowd.lip w x≤force w b^2*Crowd.lip w y := by
  have hq := h.lo
  have hD := h.B
  have hx' := (h.A.trans ha.1).trans_le hx.1
  have hy' := (h.A.trans hb.1).trans_le hy.1
  have hz := sub_pos.mpr (ha.1.trans_le hx.1)
  have hz' := sub_pos.mpr (hb.1.trans_le hy.1)
  have hX := sub_pos.mpr (hx.2.trans_lt h.xy)
  have hY := sub_pos.mpr (hy.2.trans_lt h.xy)
  have hba : 0≤bulk w x := by unfold bulk;positivity
  have hbb : 0≤bulk w y := by unfold bulk;positivity
  have hda : 0≤distance w a x := by unfold distance;positivity
  have hdb : 0≤distance w b y := by unfold distance;positivity
  have hu := h.bulk_le hx' hxy
  have hp := h.power_ratio (h.A.trans ha.1) hab hx.1 hy.1 hd
  have hr := h.high_ratio ht ha.1 hab
  have hh := div_nonneg (neg_nonneg.mpr hA) (sub_pos.mpr ha.1).le
  have hw := div_pos (power_pos w (h.A.trans ha.1)) (power_pos w hx')
  rw [h.minus_formula ha hx,h.minus_formula hb hy]
  gcongr

theorem inward (h₁ : 0≤surplus w) (h₂ : freq w≤w.P*w.X)
    (ha : a∈Ioo w.A w.X) (hb : b∈Ioo w.A w.X) (hab : a≤b) :
    tension w b≤tension w a := by
  have ht : drive w b≤drive w a := sub_le_sub_left (mul_le_mul_of_nonneg_left hab h.exponent.le) _
  have hz (t : ℝ) (ht : t∈Icc 0 1) :
      mix w.X a t∈Icc a w.X ∧ mix w.X b t∈Icc b w.X ∧
        mix w.X a t≤mix w.X b t ∧ mix w.X b t-b≤mix w.X a t-a := by
    refine ⟨⟨Newton.mix_ge ht ha.2.le le_rfl,Newton.mix_le ht le_rfl ha.2.le⟩,
      ⟨Newton.mix_ge ht hb.2.le le_rfl,Newton.mix_le ht le_rfl hb.2.le⟩,?_,?_⟩
    · unfold mix;linarith only [mul_le_mul_of_nonneg_right hab ht.1]
    unfold mix;linarith only [mul_le_mul_of_nonneg_right hab (sub_nonneg.mpr ht.2)]
  rcases le_total 0 (drive w b) with hp|hp
  · apply forwards (h.above_zero ha (hp.trans ht))
    rw [h.tension_sq ha,h.tension_sq hb]
    apply mean_le (lip_cont w) (lip_cont w) h.X h.X (h.A.trans hb.1) (h.A.trans ha.1)
    intro t ht
    obtain ⟨hx,hy,hxy,hd⟩ := hz t ht
    exact h.plus_le h₂ ha hb hab hp hx hy hxy hd
  rcases le_total 0 (drive w a) with he|he
  · exact (h.below hb hp).trans (h.above_zero ha he)
  apply backwards (h.below hb hp)
  rw [h.tension_sq ha,h.tension_sq hb]
  apply mean_le (lip_cont w) (lip_cont w) h.X h.X (h.A.trans ha.1) (h.A.trans hb.1)
  intro t ht
  obtain ⟨hx,hy,hxy,hd⟩ := hz t ht
  exact h.minus_le h₁ ha hb hab he hx hy hxy hd (h.distance_le hab hb.2 ht)
end Roots
end Chambers.Fence.Crowd
