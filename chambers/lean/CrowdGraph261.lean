import CrowdCoefficient261
/-! Parameter graph for the second-order locus. Its section
over each angular determinant and real slope is an interval. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd.Edge
open SecPair.Base
variable {P : SecPair.Base} {x u r A s : ℝ}
def den (x u r : ℝ) := (1+3*u)*r+x
def U₀ (x u r : ℝ) := -coef x u r 0 / den x u r
def plot (x u r : ℝ) : SecPair.Base := make x u r (U₀ x u r)

theorem linear (x u r A : ℝ) : coef x u r A=coef x u r 0+den x u r*A := by unfold coef den;ring

structure Base (x u r : ℝ) : Prop where
  disc : x^2<4*u
  top : u<1
  ray : 0<r
  trace : 0<x+r
  lo : coef x u r 0<0
  hi : 0<coef x u r (1-u)
theorem Base.up (h : Base x u r) : 0<u := by linarith only [h.disc,sq_nonneg x]
theorem Base.gap (h : Base x u r) : 0<den x u r := by
  unfold den;linarith only [h.trace,mul_pos h.up h.ray]
theorem Base.value (h : Base x u r) : Edge (plot x u r) := by
  have he : den x u r*U₀ x u r= -coef x u r 0 := mul_div_cancel₀ _ h.gap.ne'
  have hv : 0<U₀ x u r := div_pos (neg_pos.mpr h.lo) h.gap
  have hk : U₀ x u r<1-u := by
    apply (mul_lt_mul_iff_of_pos_left h.gap).mp
    have hh := h.hi
    rw [linear] at hh
    linarith only [he,hh]
  unfold plot
  refine ⟨⟨h.disc,by rw [make_a];exact hv,by rw [make_a];exact hk⟩,h.trace,?_⟩
  rw [first_formula,make_a]
  change coef x u r (U₀ x u r)=0
  rw [linear,he,add_neg_cancel]
theorem parts (h : Edge P) : Base P.x P.u P.r ∧ plot P.x P.u P.r=P := by
  have hr := h.side.1
  have hu : P.u<1 := by linarith only [h.1.peg,h.1.radial]
  have hd : 0<den P.x P.u P.r := by
    have hv := h.2.1
    unfold d at hv
    unfold den;linarith only [hv,mul_pos h.1.up hr]
  have hh := h.2.2
  rw [first_formula,linear] at hh
  have ha : U₀ P.x P.u P.r=P.a := (div_eq_iff hd.ne').mpr (by linarith only [hh])
  refine ⟨⟨h.1.definite,hu,hr,h.2.1,by linarith only [hh,mul_pos hd h.1.peg],?_⟩,by rw [plot,ha,make_self]⟩
  rw [linear]
  linarith only [hh,mul_lt_mul_of_pos_left h.1.radial hd]
theorem central (hu : 0<u) (hh : u<1) (hr : 0<r) : Base 0 u r := by
  refine ⟨by linarith only [hu],hh,hr,by simpa using hr,?_,?_⟩ <;> unfold coef
  · linarith only [mul_pos (mul_pos hr hu) (sub_pos.mpr hh)]
  linarith only [mul_pos (mul_pos hr (sub_pos.mpr hh)) (show 0<1+u by linarith only [hu])]

theorem front (h : Base x u r) (hs : 0≤s) : 0<coef s u r (1-u) := by
  have hv := (central h.up h.top h.ray).hi
  unfold coef at hv ⊢
  linarith only [hv,mul_nonneg h.ray.le (sq_nonneg s),mul_nonneg hs
    (show 0≤(1+2*u)*r^2+1 by have := h.up;positivity)]
theorem back (h : Base x u r) (hs : x≤s) : 0<coef s u r (1-u) := by
  have hx := h.hi
  have hm : coef (-r) u r (1-u)<0 := by
    unfold coef;linarith only [mul_pos h.ray (sq_pos_of_pos h.up),mul_pos h.up (pow_pos h.ray 3)]
  have ht : 0<r*(x-r)+(1+2*u)*r^2+1 := by
    apply pos_of_mul_pos_right (a:=x+r) _ h.trace.le
    unfold coef at hm hx
    linarith only [hm,hx]
  have hv := h.ray
  have hp : 0≤r*(x+s)+(1+2*u)*r^2+1 := by
    linarith only [ht,mul_pos h.ray (show 0<s+r by linarith only [hs,h.trace])]
  unfold coef at hx ⊢
  linarith only [hx,mul_nonneg (sub_nonneg.mpr hs) hp]

theorem pinch (h : Base x u r) (hs : s∈Icc 0 1) : Base (s*x) u r := by
  have hk : (s*x)^2<4*u := (show (s*x)^2≤x^2 by
    rw [mul_pow];exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hs.1 hs.2)).trans_lt h.disc
  have hn : 0<s*x+r ∧ 0<coef (s*x) u r (1-u) := by
    rcases le_total 0 x with hx|hx
    · exact ⟨add_pos_of_nonneg_of_pos (mul_nonneg hs.1 hx) h.ray, front h (mul_nonneg hs.1 hx)⟩
    have hv : x≤s*x := by linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.2) hx]
    exact ⟨by linarith only [hv,h.trace],back h hv⟩
  refine ⟨hk,h.top,h.ray,hn.1,?_,hn.2⟩
  have ha := h.lo
  have hb := (central h.up h.top h.ray).lo
  rcases hs.1.eq_or_lt with he|hv
  · rwa [←he,zero_mul]
  unfold coef at ha hb ⊢
  linarith only [mul_neg_of_pos_of_neg hv ha,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.2) hb.le,
    mul_nonneg (mul_nonneg (mul_nonneg hv.le (sub_nonneg.mpr hs.2)) h.ray.le) (sq_nonneg x)]
end Chambers.Fence.Crowd.Edge
