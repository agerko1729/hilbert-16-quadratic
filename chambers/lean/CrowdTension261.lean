import CrowdDamp261

/-! Lowering the lone reciprocal root at fixed height
decreases the signed, tail-weighted damping. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd
variable {w : Binest.Data} {d v a b : ℝ}

theorem backwards (ha : a≤0) (hh : b^2≤a^2) : a≤b := by
  by_contra! hn
  exact hh.not_gt (by nlinarith only [mul_pos_of_neg_of_neg (sub_neg.mpr hn) (add_neg_of_neg_of_nonpos (hn.trans_le ha) ha)])
theorem forwards (hb : 0≤b) (hh : a^2≤b^2) : a≤b := by
  by_contra! hn
  exact hh.not_gt (by nlinarith only [mul_pos (sub_pos.mpr hn) (add_pos_of_pos_of_nonneg (hb.trans_lt hn) hb)])

def factorD (w : Binest.Data) (v : ℝ) := power w v/((v-w.A)*(-w.Y-v))
theorem tension_eq (w : Binest.Data) (v : ℝ) :
    tension w v=factorD w v*(drive w v*Real.sqrt (tail w v)) := by unfold tension factorD force;ring

namespace Roots
variable (h : Roots w)
include h
theorem factorD_pos (hv : v∈Ioo w.A w.X) : 0<factorD w v :=
  div_pos (power_pos _ (h.A.trans hv.1)) (mul_pos (sub_pos.mpr hv.1) (sub_pos.mpr (hv.2.trans h.xy)))
theorem tension_sq (hv : v∈Ioo w.A w.X) : tension w v^2=force w v^2*tail w v := by
  rw [tension,mul_pow,Real.sq_sqrt (h.tail_pos (Ioo_subset_Ioc_self hv)).le]
theorem below (hv : v∈Ioo w.A w.X) (he : drive w v≤0) : tension w v≤0 := by
  rw [tension_eq];exact mul_nonpos_of_nonneg_of_nonpos (h.factorD_pos hv).le
    (mul_nonpos_of_nonpos_of_nonneg he (Real.sqrt_nonneg _))
theorem above_zero (hv : v∈Ioo w.A w.X) (he : 0≤drive w v) : 0≤tension w v := by
  rw [tension_eq];exact mul_nonneg (h.factorD_pos hv).le (mul_nonneg he (Real.sqrt_nonneg _))
theorem drive_le (hd : d≤w.B) (v : ℝ) : drive (Crowd.closer w d) v≤drive w v := sub_le_sub_right (h.freq_le hd) _

theorem compensates (hd : d∈Ioc 0 w.B) (hv : 0<v) (he : drive w v≤0) :
    drive w v^2≤drive (Crowd.closer w d) v^2*mass w d v := by
  have h₁ : drive (Crowd.closer w d) v=drive w v-(1+w.q)*(w.B-d) := by
    unfold drive Crowd.closer freq Binest.Data.D Binest.Data.P;ring
  have h₂ : 0≤2*(1+w.q)*(v+d)+drive w v := by
    unfold drive Binest.Data.P
    linarith only [hv,h.freq_pos,mul_pos (add_pos zero_lt_one h.lo) hd.1]
  rw [h₁,mass,←mul_div_assoc,le_div_iff₀ (add_pos hv h.B)]
  linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hd.2) (neg_nonneg.mpr he)) h₂,
    mul_nonneg (sq_nonneg ((1+w.q)*(w.B-d))) (add_pos hv hd.1).le]

theorem at_fixed (hd : d∈Ioc 0 w.B) (hv : v∈Ioo w.A w.X) : tension (Crowd.closer w d) v≤tension w v := by
  let u := Crowd.closer w d
  have hg : drive u v≤drive w v := h.drive_le hd.2 v
  have hr := h.tail_range hd (Ioo_subset_Ioc_self hv)
  rw [tension_eq,tension_eq]
  apply mul_le_mul_of_nonneg_left _ (h.factorD_pos hv).le
  change drive u v*Real.sqrt (tail u v)≤drive w v*Real.sqrt (tail w v)
  rcases le_total 0 (drive w v) with ht|ht
  · exact mul_le_mul hg (Real.sqrt_le_sqrt hr.2) (Real.sqrt_nonneg _) ht
  apply backwards (mul_nonpos_of_nonpos_of_nonneg (hg.trans ht) (Real.sqrt_nonneg _))
  have hs := (h.tail_pos (Ioo_subset_Ioc_self hv)).le
  have hs' : 0≤tail u v := ((h.closer hd.1).tail_pos (Ioo_subset_Ioc_self hv)).le
  rw [mul_pow,mul_pow,Real.sq_sqrt hs,Real.sq_sqrt hs']
  have hc : drive w v^2≤drive u v^2*mass w d v := h.compensates hd (h.A.trans hv.1) ht
  calc
    _ ≤ (drive u v^2*mass w d v)*tail w v := mul_le_mul_of_nonneg_right hc hs
    _ ≤ drive u v^2*tail u v := by rw [mul_assoc];exact mul_le_mul_of_nonneg_left hr.1 (sq_nonneg _)

end Roots
end Chambers.Fence.Crowd
