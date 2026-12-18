import SingleArch261
open Set
noncomputable section
namespace Chambers.Flank.Arch
variable {g j x a t b c : ℝ}

theorem harmonic (hb : 0<b) (hc : 0<c) : 1/(1+b)+1/(1+c)<1+1/(1+b+c) := by
  have he := mul_pos (mul_pos hb hc) (show 0<2+b+c by linarith only [hb,hc])
  field_simp
  linarith only [he]

theorem Floor.bottom (h : Floor g j x) (ha : 1<a) : 0<scale j a 0 ∧ 0<sign j x a 0 := by
  have hj := zero_lt_one.trans h.pos
  have he : j-1<scale j a 0 := by
    unfold scale
    linarith only [mul_pos (sub_pos.mpr h.pos) (zero_lt_one.trans ha)]
  have hw := (sub_pos.mpr h.pos).trans he
  have hb := mul_pos h.l hw
  have hc := mul_pos (h.l.trans h.other) hw
  refine ⟨hw,?_⟩
  have ht := harmonic hb hc
  have hd : 1/(1+x*scale j a 0+(1-x)*scale j a 0)<1/j :=
    one_div_lt_one_div_of_lt hj (by linarith only [he])
  unfold sign
  rw [add_zero]
  linarith only [ht,hd]

theorem inv_interp (hb : 0<b) (hc : 0<c) (ht : t∈unitInterval) :
    1/((1-t)*b+t*c)≤(1-t)*(1/b)+t*(1/c) := by
  have he := mul_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ht.1) (sq_nonneg (b-c))
  have hh : 0<(1-t)*b+t*c := by
    rcases ht.1.eq_or_lt with hn|hn
    · simpa [←hn] using hb
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hb.le) (mul_pos hn hc)
  field_simp
  linarith only [he]

theorem Lift.convex (h : Lift g j x a t) (hu : 0≤t) {s : ℝ} (hs : s∈unitInterval) :
    0<sign j x a (s*t) := by
  obtain ⟨hl,hr⟩ := h.toFloor.bottom h.high
  have hc (w : ℝ) (hw : 0<w) : 1/(1+w*scale j a (s*t)) ≤
      (1-s)*(1/(1+w*scale j a 0))+s*(1/(1+w*scale j a t)) := by
    rw [show 1+w*scale j a (s*t)=(1-s)*(1+w*scale j a 0)+s*(1+w*scale j a t) by unfold scale;ring]
    exact inv_interp (add_pos zero_lt_one (mul_pos hw hl)) (add_pos zero_lt_one (mul_pos hw h.height)) hs
  have hf := hc x h.l
  have hi := hc (1-x) (h.l.trans h.toFloor.other)
  have ht := inv_interp (sub_pos.mpr h.high) (show 0<a+t-1 by linarith only [h.high,hu]) hs
  rw [show (1-s)*(a-1)+s*(a+t-1)=a+s*t-1 by ring] at ht
  have hp := Binest.Simul.above hr h.merit hs
  unfold Binest.Simul.mix sign at hp
  simp only [add_zero] at hp
  unfold sign
  linarith only [hp,ht,hf,hi]
end Chambers.Flank.Arch