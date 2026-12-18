import BendLevels261
open Set
noncomputable section
namespace Chambers.Flank.Slopes
variable {w : Slopes} {g x y : ℝ} (h : w.Sector g)
include h

theorem Sector.higher (hte : x≤y) : w.S x≤w.S y :=
  add_le_add_right (mul_le_mul_of_nonneg_left hte h.k.le) _

theorem Sector.better (hx : 0<w.S x) (hte : x≤y) : w.cost x≤w.cost y := by
  have hn : 0<1-w.e := by linarith only [h.right]
  have hu := h.higher hte
  have hb : w.b x≤w.b y := mul_le_mul_of_nonneg_left hu h.left.le
  have hc : w.c x≤w.c y := mul_le_mul_of_nonneg_left hu hn.le
  have hp : 0<w.b x := mul_pos h.left hx
  have hq : 0<w.c x := mul_pos hn hx
  unfold cost
  gcongr

theorem Sector.rising (hx : 0<x) (hs : 0<w.S x) (hle : x≤y) : w.radius x≤w.radius y := by
  have hp := add_pos zero_lt_one hx
  have hq := add_pos zero_lt_one (hx.trans_le hle)
  have ha : w.a x/(1+x) ≤ w.a y/(1+y) := by
    rw [div_le_div_iff₀ hp hq]
    unfold a
    nlinarith only [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr h.u.le)]
  have hb : (w.S x)^2/(1+x) ≤ (w.S y)^2/(1+y) := by
    rw [div_le_div_iff₀ hp hq]
    have he : (w.S y)^2*(1+x)-(w.S x)^2*(1+y)=(y-x)*
        (w.S x*(2*(w.u-1)+w.k*x)+w.k^2*(1+x)*(y-x)) := by
      unfold S Slopes.k;ring
    apply sub_nonneg.mp
    rw [he]
    have hr := sub_pos.mpr h.u
    have hu := h.k
    have hv := sub_nonneg.mpr hle
    positivity
  have hc : 0≤w.a y/(1+y) := (div_pos (add_pos zero_lt_one
    (mul_pos (zero_lt_one.trans h.u) (hx.trans_le hle))) hq).le
  have hmul := mul_le_mul ha hb (div_nonneg (sq_nonneg _) hp.le) hc
  simpa only [div_mul_div_comm,←pow_two,radius] using hmul

theorem Sector.raise (hx : w.Clear g x) (hy : x≤y) : w.Clear g y := by
  have he : 0≤1-1/w.u := sub_nonneg.mpr ((div_le_one (zero_lt_one.trans h.u)).mpr h.u.le)
  have hc := pos_of_mul_pos_right (he.trans_lt hx.sign) hx.pos.le
  exact ⟨hx.pos.trans_le hy,hx.sum.trans_le (h.higher hy),hx.delta.trans_le
    (mul_le_mul_of_nonneg_left (h.rising hx.pos hx.sum hy) h.coef.le),
    hx.sign.trans_le (mul_le_mul hy (h.better hx.sum hy) hc.le (hx.pos.le.trans hy))⟩

end Chambers.Flank.Slopes