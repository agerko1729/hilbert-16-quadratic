import SingleArch261
open Set
noncomputable section
namespace Chambers.Flank.Arch
variable {g j x a t b u : ℝ}
def Q (j x : ℝ) := mass j x*(j-1)^2
def limit (j x : ℝ) := 1+(j-2)^2/Q j x
def enough (j x a : ℝ) := (j-2)^2*a<Q j x*(a+1)^2

theorem Floor.fee (h : Floor g j x) : 0<Q j x := mul_pos h.weight (sq_pos_of_pos (sub_pos.mpr h.pos))
theorem Floor.rich (h : Floor g j x) (ha : limit j x<a) : 1<a ∧ enough j x a := by
  have hr := div_nonneg (sq_nonneg (j-2)) h.fee.le
  unfold limit at ha
  have ht : 1<a := by linarith only [ha,hr]
  have hb := (div_lt_iff₀ h.fee).mp (show (j-2)^2/Q j x<a by linarith only [ha])
  have he := mul_lt_mul_of_pos_right hb (zero_lt_one.trans ht)
  refine ⟨ht,?_⟩
  unfold enough
  linarith only [he,mul_pos h.fee (show 0<2*a+1 by linarith only [ht])]

theorem Floor.raise (h : Floor g j x) (ha : 1<a) (hb : a≤b) (he : enough j x a) : enough j x b := by
  have hd := (zero_lt_one.trans ha).trans_le hb
  have he' := mul_lt_mul_of_pos_left he hd
  have hr : 0<a*b-1 := sub_pos.mpr (one_lt_mul_of_lt_of_le ha (ha.le.trans hb))
  have hf := mul_nonneg h.fee.le (mul_nonneg (sub_nonneg.mpr hb) hr.le)
  unfold enough
  apply lt_of_mul_lt_mul_left _ (zero_lt_one.trans ha).le
  linarith only [he',hf]

theorem angle₀ (ha : 1<a) :
    (j-2)^2*(a+0)^2<mass j x*a*(scale j a 0)^2 ↔ enough j x a := by
  rw [show (j-2)^2*(a+0)^2=a*((j-2)^2*a) by ring,
    show mass j x*a*(scale j a 0)^2=a*(Q j x*(a+1)^2) by unfold Q scale;ring]
  exact mul_lt_mul_iff_right₀ (zero_lt_one.trans ha)

theorem Lift.keep (h : Lift g j x a t) (hu : 0≤u) (ht : u≤t) :
    0<scale j a u ∧ (j-2)^2*(a+u)^2<mass j x*a*(scale j a u)^2 := by
  have ha := zero_lt_one.trans h.high
  have hm := add_pos_of_pos_of_nonneg ha hu
  have hl := add_pos_of_pos_of_nonneg ha (hu.trans ht)
  have he : (a+u)*scale j a t≤(a+t)*scale j a u := by
    unfold scale
    linarith only [mul_nonneg (sub_nonneg.mpr ht) (show 0≤a+j-1 by linarith only [ha,h.pos])]
  have hp := mul_pos hm h.height
  have hw : 0<scale j a u := pos_of_mul_pos_right (hp.trans_le he) hl.le
  refine ⟨hw,?_⟩
  have hf := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le he 2) (mul_pos h.toFloor.weight ha).le
  have hg := mul_lt_mul_of_pos_left h.gap (sq_pos_of_pos hm)
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (a+t))
  linarith only [hf,hg]
end Chambers.Flank.Arch