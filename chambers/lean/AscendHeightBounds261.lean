/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- Explicit compact sublevel intervals for the saddle height on y>0. -/
import AscendForceEnvelope261
open Set FourCycles FourCycles.Saddle
open ChamberFlightTail (inc)
open ChamberForceEnvelope (Sector)
noncomputable section
namespace ChamberHeightBounds
variable {p : Params} {x M : ℝ}

def small (p : Params) (M : ℝ) := p.A/(2*(1+M))
def large (p : Params) (M : ℝ) := (S p (2*p.A)+2*p.k*M)^p.k⁻¹

theorem lower_pos (h : Sector p) (hm : 0 ≤ M) : 0 < small p M := by
  have := h.A
  unfold small;positivity

theorem upper_base (h : Sector p) (hm : 0 ≤ M) : 0 < S p (2*p.A)+2*p.k*M := by
  have ha := h.A
  have hk := h.k
  have hv := S_pos p (show 0 < 2*p.A by positivity)
  positivity

theorem upper_pos (h : Sector p) (hm : 0 ≤ M) : 0 < large p M :=
  Real.rpow_pos_of_pos (upper_base h hm) _

theorem mesh (h : Sector p) (hx : 0 < x) : x ≤ (1+x)*S p x := by
  have hp := S_pos p hx
  rcases le_total x 1 with hh|hh
  · have hr := Real.rpow_le_rpow_of_exponent_ge hx hh h.ktop
    rw [Real.rpow_one] at hr
    exact hr.trans (le_mul_of_one_le_left hp.le (by linarith only [hx]))
  have hr := Real.one_le_rpow hh h.k.le
  linarith only [hp,mul_le_mul_of_nonneg_left (show 1 ≤ S p x from hr) hx.le]

theorem down (h : Sector p) (hx : 0 < x) (hl : x ≤ p.A/2) :
    p.A/(2*x) ≤ height p x+1 := by
  let T := fun y => (p.A/2)/y-height p y
  have ha := h.A
  have hd (y : ℝ) (hy : 0 < y) : HasDerivAt T (- (p.A/2)/y^2-heightD p y) y := by
    have ht := ((hasDerivAt_const y (p.A/2)).fun_div (hasDerivAt_id' y) hy.ne').fun_sub
       (height_derivative p h.range hy)
    exact ht.congr_deriv (by ring)
  have hr : T x ≤ T (p.A/2) := by
    refine inc hl (fun _ he => (hd _ (hx.trans_le he.1)).continuousAt.continuousWithinAt) ?_
    intro y he
    have hy := hx.trans he.1
    have hu := mul_le_mul (show p.A/2 ≤ p.A-y by linarith only [he.2])
      (mesh h hy) hy.le (show 0 ≤ p.A-y by linarith only [he.2,ha])
    refine ⟨_,hd y hy,?_⟩
    unfold heightD
    field_simp
    linarith only [hu]
  unfold T at hr
  rw [div_self (by positivity : p.A/2 ≠ 0), div_div] at hr
  linarith only [hr,height_pos p h.range (by positivity : 0 < p.A/2) (by linarith only [ha])]

theorem up (h : Sector p) (hl : 2*p.A ≤ x) :
    S p x ≤ S p (2*p.A)+2*p.k*height p x := by
  let T := fun y => 2*p.k*height p y-S p y
  have ha := h.A
  have hk := h.k
  have hx : 0 < 2*p.A := by positivity
  have hd (y : ℝ) (hy : 0 < y) : HasDerivAt T (2*p.k*heightD p y-Sd p y) y :=
    ((height_derivative p h.range hy).const_mul _).fun_sub (S_deriv p hy)
  have hr : T (2*p.A) ≤ T x := by
    refine inc hl (fun _ he => (hd _ (hx.trans_le he.1)).continuousAt.continuousWithinAt) ?_
    intro y he
    have hy := hx.trans he.1
    have hs := S_pos p hy
    have hu : y^2 ≤ 2*(y-p.A)*(1+y) := by
      linarith only [mul_le_mul_of_nonneg_right he.1.le hy.le,he.1,ha]
    refine ⟨_,hd y hy,?_⟩
    unfold heightD Sd
    field_simp
    nlinarith only [hu,mul_le_mul_of_nonneg_right hu (mul_pos hk hs).le]
  unfold T at hr
  have hv := height_pos p h.range hx (by linarith only [ha])
  linarith only [hr,mul_pos hk hv]

theorem both (h : Sector p) (hm : 0 ≤ M) (y : ℝ) (hy : 0 < y) (ht : height p y ≤ M) :
    y ∈ Icc (small p M) (large p M) := by
  have ha := h.A
  have hk := h.k
  constructor
  · unfold small
    apply (div_le_iff₀ (by positivity)).mpr
    rcases le_total y (p.A/2) with hl|hl
    · have hv := (div_le_iff₀ (by positivity : 0 < 2*y)).mp (down h hy hl)
      linarith only [hv,mul_le_mul_of_nonneg_right ht hy.le]
    linarith only [hl,mul_nonneg hy.le hm]
  refine (Real.rpow_le_rpow_iff hy.le (upper_pos h hm).le hk).mp ?_
  unfold large
  rw [Real.rpow_inv_rpow (upper_base h hm).le hk.ne']
  change S p y ≤ _
  rcases le_total (2*p.A) y with hl|hl
  · linarith only [up h hl,mul_le_mul_of_nonneg_left ht hk.le]
  exact (Real.rpow_le_rpow hy.le hl hk.le).trans (le_add_of_nonneg_right (by positivity))

end ChamberHeightBounds
