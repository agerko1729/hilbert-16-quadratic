import CrowdTension261

/-! Ordering the separate geometric factors in the
tail integral. The two estimates apply on opposite
sides of the damping zero. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd
open Newton (mix)
variable {w : Binest.Data} {a b x y t : ℝ}
def width (w : Binest.Data) (v x : ℝ) := (1+w.A*(x-v)/(x*(v-w.A)))*(x/v)^w.q
def distance (w : Binest.Data) (v x : ℝ) := (-w.Y-x)/(-w.Y-v)^2
def bulk (w : Binest.Data) (x : ℝ) := (1+w.B/x)*(x-w.A)

namespace Roots
variable (h : Roots w)
include h

theorem width_eq (ha : w.A<a) (hx : a≤x) :
    width w a x=power w a/power w x*(x-w.A)/(a-w.A) := by
  have ha' := h.A.trans ha
  have hx' := ha'.trans_le hx
  unfold width power
  rw [Real.div_rpow hx'.le ha'.le,Real.rpow_sub ha',Real.rpow_sub hx',Real.rpow_one,Real.rpow_one]
  field_simp [(sub_pos.mpr ha).ne']
  ring
theorem width_pos (ha : w.A<a) (hx : a≤x) : 0<width w a x := by
  rw [h.width_eq ha hx]
  exact div_pos (mul_pos (div_pos (power_pos _ (h.A.trans ha)) (power_pos _ ((h.A.trans ha).trans_le hx)))
    (sub_pos.mpr (ha.trans_le hx))) (sub_pos.mpr ha)
theorem width_le (ha : w.A<a) (hab : a≤b) (hx : a≤x) (hy : b≤y) (hxy : x≤y) (hd : y-b≤x-a) :
    width w b y≤width w a x := by
  have hA := h.A
  have ha' := h.A.trans ha
  have hb' := ha'.trans_le hab
  have hx' := ha'.trans_le hx
  have hy' := hb'.trans_le hy
  have hu : y/b≤x/a := by
    rw [div_le_div_iff₀ hb' ha']
    linarith only [mul_le_mul_of_nonneg_right hd ha'.le,
      mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr hx)]
  have h₁ := sub_nonneg.mpr hx
  have h₂ := sub_nonneg.mpr hy
  have h₃ := sub_pos.mpr ha
  have h₄ := sub_pos.mpr (ha.trans_le hab)
  have he := Real.rpow_le_rpow (div_pos hy' hb').le hu h.lo.le
  have hsmall : 1+w.A*(y-b)/(y*(b-w.A))≤1+w.A*(x-a)/(x*(a-w.A)) := by gcongr
  exact mul_le_mul hsmall he (Real.rpow_nonneg (div_pos hy' hb').le _) (by positivity)

theorem power_ratio (ha : 0<a) (hab : a≤b) (hx : a≤x) (hy : b≤y) (hd : y-b≤x-a) :
    power w a/power w x≤power w b/power w y := by
  have hb := ha.trans_le hab
  have hx' := ha.trans_le hx
  have hy' := hb.trans_le hy
  unfold power
  rw [←Real.div_rpow ha.le hx'.le,←Real.div_rpow hb.le hy'.le]
  apply Real.rpow_le_rpow (div_pos ha hx').le _ (sub_nonneg.mpr h.hi.le)
  rw [div_le_div_iff₀ hx' hy']
  linarith only [mul_le_mul_of_nonneg_right hd ha.le,mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr hx)]

theorem distance_le (hab : a≤b) (hb : b<w.X) (ht : t∈Icc 0 1) :
    distance w a (mix w.X a t)≤distance w b (mix w.X b t) := by
  have hB := sub_pos.mpr (hb.trans h.xy)
  have hA := sub_pos.mpr (hab.trans_lt (hb.trans h.xy))
  have hX := sub_pos.mpr h.xy
  have ht' := sub_nonneg.mpr ht.2
  have ht'' := ht.1
  have he (v : ℝ) (hv : 0< -w.Y-v) :
      distance w v (mix w.X v t)=(-w.Y-w.X)*(1-t)/(-w.Y-v)^2+t/(-w.Y-v) := by
    unfold distance mix;field_simp;ring
  rw [he _ hA,he _ hB]
  gcongr
theorem bulk_le (hx : 0<x) (hxy : x≤y) : bulk w x≤bulk w y := by
  have he (v : ℝ) (hv : 0<v) : bulk w v=v-w.A+w.B-w.A*w.B/v := by unfold bulk;field_simp;ring
  rw [he _ hx,he _ (hx.trans_le hxy)]
  have hA := h.A
  have hB := h.B
  gcongr

theorem low_ratio (ht : freq w≤w.P*w.X) (hab : a≤b) (hb : b<w.X) :
    drive w b/(-w.Y-b)≤drive w a/(-w.Y-a) := by
  rw [div_le_div_iff₀ (sub_pos.mpr (hb.trans h.xy)) (sub_pos.mpr (hab.trans_lt (hb.trans h.xy)))]
  unfold drive
  have hi := ht.trans (mul_le_mul_of_nonneg_left h.xy.le h.exponent.le)
  linarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hab)]
theorem high_ratio (ht : 0≤surplus w) (ha : w.A<a) (hab : a≤b) :
    -drive w a/(a-w.A)≤ -drive w b/(b-w.A) := by
  rw [div_le_div_iff₀ (sub_pos.mpr ha) (sub_pos.mpr (ha.trans_le hab))]
  unfold drive
  unfold surplus at ht
  linarith only [mul_nonneg ht (sub_nonneg.mpr hab)]

end Roots
end Chambers.Fence.Crowd
