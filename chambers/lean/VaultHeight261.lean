import VaultCloud261
open Set
noncomputable section
namespace Chambers.Fence.Vault
variable {q a r d f : ℝ}
def height (q a : ℝ) := 1+((1+2*q)/a+q)/(1-q)+(a+1+2*q)^2/((1-q)*q)
namespace Cloud
variable (h : Cloud q a r)
include h
theorem raise (hd : 0<d) (hf : d≤f) (hw : Warm (shape q a r d)) : Warm (shape q a r f) := by
  have hp := hd.trans_le hf
  have he : extent q a r d ≤ extent q a r f := by
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (sub_nonneg.mpr h.hi.le) h.lo.le)
    exact add_le_add (gain_mono h.lo h.climb (by norm_num) le_rfl hd hp hf)
      (mul_le_mul_of_nonneg_left (gain_mono h.lo h.climb le_rfl (by norm_num) hd hp hf)
        (by linarith only [h.size]))
  have hg : (1+d)/length q a d ≤ (1+f)/length q a f := by
    apply (div_le_div_iff₀ (h.wide hd) (h.wide hp)).mpr
    unfold length L
    simp only [←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ h.lo.le
    linarith only [hf]
  have hv : pressure q a r d ≤ pressure q a r f := by
    unfold pressure
    exact sub_le_sub_right (add_le_add
      (mul_le_mul_of_nonneg_left (sub_le_sub_right (mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr h.hi.le)) _) h.climb.le)
      (mul_le_mul_of_nonneg_left hg (div_nonneg h.climb.le h.pos.le))) _
  obtain ⟨ha,hb⟩ := (h.warmth hd).mp hw
  exact (h.warmth hp).mpr ⟨ha.trans_le he,hb.trans_le hv⟩

theorem high : 0<height q a := by
  have hh := sub_pos.mpr h.hi
  have ha := h.climb
  have hq := h.lo
  unfold height
  positivity
theorem summit (hh : height q a≤d) : Warm (shape q a r d) := by
  have hd := h.high.trans_le hh
  have hk := sub_pos.mpr h.hi
  have ha := h.climb
  have hq := h.lo
  have hr := h.pos
  have he := h.wide hd
  have hs : 0<1+d := by positivity
  have hi : 0<((1+2*q)/a+q)/(1-q) := by positivity
  have hj : 0<(a+1+2*q)^2/((1-q)*q) := by positivity
  unfold height at hh
  have hm : (1+2*q)/a+q < d*(1-q) := (div_lt_iff₀ hk).mp (by linarith only [hh,hj])
  have hn : (a+1+2*q)^2<d*((1-q)*q) := (div_lt_iff₀ (mul_pos hk hq)).mp (by linarith only [hh,hi])
  have ht : 1+2*q<((1-q)*d-q)*a := (div_lt_iff₀ ha).mp (by linarith only [hm])
  have hp : 0<pressure q a r d := by
    unfold pressure
    linarith only [ht,mul_pos (div_pos ha hr) (div_pos hs he)]
  have hv : N q a d < (a+1+2*q)*(1+d) := by
    unfold N;linarith only [mul_pos (show 0<1+2*q by positivity) hd]
  have hl : 1+d<length q a d := by
    unfold length L;apply (lt_div_iff₀ hq).mpr
    linarith only [mul_pos ha hs]
  have hg : (1+d)^2<4*(r*(length q a d)^2+1+length q a d) := by
    have hl' := pow_lt_pow_left₀ hl hs.le (by norm_num : (2:ℕ)≠0)
    linarith only [hl',mul_lt_mul_of_pos_right h.size (sq_pos_of_pos he),he]
  have hw : (N q a d)^2<(shape q a r d).width := by
    change _<4*(1-q)*q*d*(r*(length q a d)^2+1+length q a d)
    have hv' := pow_lt_pow_left₀ hv (h.east hd).le (by norm_num : (2:ℕ)≠0)
    linarith only [hv',mul_lt_mul_of_pos_right hn (sq_pos_of_pos hs),
      mul_lt_mul_of_pos_left hg (mul_pos hd (mul_pos hk hq))]
  rw [h.angle hd] at hw
  refine (h.warmth hd).mpr ⟨?_,hp⟩
  exact (mul_lt_mul_iff_right₀ (sq_pos_of_pos (h.east hd))).mp (by rwa [mul_one])
end Cloud
end Chambers.Fence.Vault