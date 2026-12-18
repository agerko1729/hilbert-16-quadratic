import CrowdMass261

/-! At equal normalized amplitude the translated
reciprocal height lies farther from the centre. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd
variable {w : Binest.Data} {d v b : ℝ}
namespace Roots
variable (h : Roots w)
include h
theorem theta_inc : StrictMonoOn (theta w) (Ioo 0 w.X) := by
  intro v hv z hz he
  exact div_lt_div_of_pos_right (h.increase (Ioo_subset_Ioc_self hv) (Ioo_subset_Ioc_self hz) he) h.factor
theorem neg_theta (hv : v∈Ioo 0 w.X) (he : v<w.A) : theta w v<0 :=
  div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr he) (h.size_pos (Ioo_subset_Ioc_self hv))) h.factor
theorem pos_theta (hv : v∈Ioo 0 w.X) (he : w.A<v) : 0<theta w v :=
  div_pos (mul_pos (sub_pos.mpr he) (h.size_pos (Ioo_subset_Ioc_self hv))) h.factor

variable (hd : d∈Ioc 0 w.B)
include hd
theorem weight_range (hv : v∈Ioc 0 w.X) :
    energy (Crowd.closer w d) v∈Icc (mass w d (min w.A v)*energy w v) (mass w d (max w.A v)*energy w v) := by
  have ha := h.size_range hd hv (r:=mass w d (min w.A v)) (s:=mass w d (max w.A v)) (by
    intro z hz
    have ha := lt_min h.A hv.1
    exact ⟨h.mass_mono hd ha (ha.trans_le hz.1) hz.1,
      h.mass_mono hd (ha.trans_le hz.1) (h.A.trans_le (le_max_left _ _)) hz.2⟩)
  rw [←(h.closer hd.1).square hv,←h.square hv,profile,profile,mul_pow,mul_pow]
  change (v-w.A)^2*_∈_
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left ha.1 (sq_nonneg (v-w.A))],
    by linarith only [mul_le_mul_of_nonneg_left ha.2 (sq_nonneg (v-w.A))]⟩

theorem norm_small : normH (Crowd.closer w d)≤normH w := by
  have hv : w.X∈Ioc 0 w.X := ⟨h.X,le_rfl⟩
  have he := (h.weight_range hd hv).2
  rw [max_eq_right h.ax.le,←h.square hv,←(h.closer hd.1).square hv] at he
  change normH (Crowd.closer w d)^2≤mass w d w.X*normH w^2 at he
  nlinarith only [he,h.factor,(h.closer hd.1).factor,
    mul_le_of_le_one_left (sq_nonneg (normH w)) (h.rate_mass hd h.X).2]

theorem energy_small (hv : v∈Ioo 0 w.X) :
    energy (Crowd.closer w d) v*energy w w.X≤energy w v*energy (Crowd.closer w d) w.X := by
  let u := Crowd.closer w d
  have hu := h.closer hd.1
  have ht := Ioo_subset_Ioc_self hv
  have he := (h.weight_range hd ht).2
  have hp : 0≤energy w v := by rw [←h.square ht];exact sq_nonneg _
  rcases le_or_gt v w.A with ha|ha
  · have hs := (h.weight_range hd (v:=w.X) ⟨h.X,le_rfl⟩).1
    rw [max_eq_left ha] at he
    rw [min_eq_left h.ax.le] at hs
    have hb : 0≤energy w w.X := by rw [←h.square ⟨h.X,le_rfl⟩];exact sq_nonneg _
    linarith only [mul_le_mul_of_nonneg_right he hb,mul_le_mul_of_nonneg_left hs hp]
  rw [max_eq_right ha.le] at he
  have hz := h.tail_eq hv.1
  have hz' : energy u w.X-energy u v=(w.X-v)^2*tail u v := hu.tail_eq hv.1
  have hq := (h.tail_range hd ⟨ha,hv.2.le⟩).1
  have hh : energy u v*tail w v≤energy w v*tail u v := by
    change energy u v≤_ at he
    change _≤tail u v at hq
    linarith only [mul_le_mul_of_nonneg_right he (h.tail_pos ⟨ha,hv.2.le⟩).le,
      mul_le_mul_of_nonneg_left hq hp]
  change energy u v*energy w w.X≤energy w v*energy u w.X
  rw [sub_eq_iff_eq_add.mp hz,sub_eq_iff_eq_add.mp hz']
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (w.X-v))]

theorem theta_small (hv : v∈Ioo 0 w.X) :
    theta (Crowd.closer w d) v^2≤theta w v^2 := by
  have hu := h.closer hd.1
  unfold theta
  rw [div_pow,div_pow,div_le_div_iff₀ (sq_pos_of_pos hu.factor) (sq_pos_of_pos h.factor)]
  unfold normH
  rw [hu.square (Ioo_subset_Ioc_self hv),hu.square ⟨hu.X,le_rfl⟩,
    h.square (Ioo_subset_Ioc_self hv),h.square ⟨h.X,le_rfl⟩]
  exact h.energy_small hd hv

theorem ordered (hv : v∈Ioo 0 w.X) (hb : b∈Ioo 0 w.X) (he : theta (Crowd.closer w d) b=theta w v) :
    (b≤v ∧ v<w.A) ∨ (v=w.A ∧ b=w.A) ∨ (w.A<v ∧ v≤b) := by
  have hu := h.closer hd.1
  have hh := h.theta_small hd hv
  rcases lt_trichotomy v w.A with h₁|rfl|h₁
  · refine .inl ⟨(hu.theta_inc.le_iff_le hb hv).mp ?_,h₁⟩
    rw [he]
    nlinarith only [h.neg_theta hv h₁,hh]
  · refine .inr (.inl ⟨rfl,hu.theta_inc.injOn hb h.mid ?_⟩)
    rw [he]
    simp [theta,profile,Crowd.closer]
  refine .inr (.inr ⟨h₁,(hu.theta_inc.le_iff_le hv hb).mp ?_⟩)
  rw [he];nlinarith only [h.pos_theta hv h₁,hh]

end Roots
end Chambers.Fence.Crowd
