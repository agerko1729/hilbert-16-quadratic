import SkiesWaveVelocity261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave
def L' (p:ℝ) (x:Box):=τ p*L p x-3*p+3*t p x*(t p x-T x)/V x
def normL (p:ℝ) (x:Box):=p-τ p*L p x
def size (p:ℝ) (x:Box):=V x/(normL p x)^2
def size' (p:ℝ) (x:Box):=(V' p x*normL p x+2*τ p*V x*L' p x)/(normL p x)^3
variable {p:ℝ} {x:Box}
theorem Base.tp (h:Base p x):0<τ p:=add_pos h.kp zero_lt_one
theorem Base.np (h:Base p x) (hs:L p x≤0):0<normL p x:=sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos h.tp.le hs).trans_lt h.power)
namespace Range
variable (h:Range p x)
include h
theorem lo: -1<L p x:=by
  have hp:0<p+S x/V x:=by
    apply pos_of_mul_pos_left _ h.vp.le
    rw [add_mul,div_mul_cancel₀ _ h.vp.ne']
    have he:=mul_pos h.width h.cp;unfold V S B at *;linarith only [he,mul_pos h.ap h.gap]
  unfold L;linarith only [mul_pos h.time hp]
theorem big:1<p^2*V x:=by
  have ha:=h.lower.trans (mul_lt_mul_of_pos_left h.outer h.power)
  unfold V;linarith only [one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le ha h.lower.le) h.side.le]
theorem moment:(k p*τ p)*(t p x*(t p x-T x))≤1:=by
  have ht:k p*(T x-t p x)=τ p*t p x-2:=by
    have he:=h.aligned;simp only [k,r,τ] at he ⊢;linear_combination -he
  have he:(k p*τ p)*(t p x*(t p x-T x))=1-(τ p*t p x-1)^2:=by linear_combination -τ p*t p x*ht
  rw [he];exact sub_le_self _ (sq_nonneg _)
theorem decay:L' p x< -normL p x:=by
  have hr:3*p<k p*τ p:=by unfold τ k;nlinarith only [sq_nonneg p]
  have hi:3*t p x*(t p x-T x)/V x<p:=by
    rw [div_lt_iff₀ h.vp]
    apply lt_of_mul_lt_mul_left _ (mul_pos h.kp h.tp).le
    linarith only [h.moment,h.big,mul_lt_mul_of_pos_right hr (mul_pos h.power h.vp)]
  unfold L' normL;linarith only [hi,h.power]
theorem shrinking (hs:L p x≤0):size' p x<0:=by
  have ht:=h.np hs
  have hv:V' p x<2*τ p*V x:=sub_lt_self _ (div_pos (mul_pos (by norm_num) h.vp) h.time)
  apply div_neg_of_neg_of_pos _ (pow_pos ht _)
  linarith only [mul_lt_mul_of_pos_right hv ht,mul_lt_mul_of_pos_left h.decay (mul_pos h.tp h.vp)]
theorem rate:L' p x=dt p x*(p+S x/V x)+t p x*(S' p x*V x-S x*V' p x)/(V x)^2:=by
  unfold L' L dt S' V' τ k;field_simp [h.vp.ne',h.time.ne'];ring
end Range
end Chambers.Skies.Median.Coast.Wave