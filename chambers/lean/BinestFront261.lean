import BinestBand261
import BinestCarry261

/-! Shear to the first weak mark. -/
open Set
noncomputable section
namespace Chambers.Binest.Data
open Chambers.Affine Wheel
variable {w : Data} {s t : ℝ}

theorem Valid.back (h : w.Valid t) (ho : 0 ≤ w.slope*(t-s))
    (ha : 0 ≤ w.slope*(s-w.left)) (hb : 0 ≤ w.slope*(s-w.right)) : w.Valid s := by
  have h₀ : 0 ≤ w.slope*(s-w.half) := by
    apply nonneg_of_mul_nonneg_right (a:=w.A+w.B) _ (add_pos h.roots.A h.roots.B)
    unfold left at ha
    unfold right at hb
    linarith only [mul_nonneg h.roots.A.le hb,mul_nonneg h.roots.B.le ha]
  obtain ⟨hn,hi⟩|hp := h.shape
  · have h₁ : 0 ≤ w.P*(s-w.half) :=
      nonneg_of_mul_nonneg_right (by rw [←mul_assoc];exact h₀) (neg_pos.mpr hn)
    have h₂ : 0 ≤ w.P*(t-s) :=
      nonneg_of_mul_nonneg_right (by rw [←mul_assoc];exact ho) (neg_pos.mpr hn)
    have h₃ : 0 < w.P*s := by
      unfold half at h₁
      have he := sq_pos_of_ne_zero (left_ne_zero_of_mul h.orient.ne')
      linarith only [h₁,mul_pos (mul_pos he h.roots.A) h.roots.B]
    have hs : s^2 ≤ t^2 := by
      rcases mul_pos_iff.mp h₃ with hh|hh
      · have := nonneg_of_mul_nonneg_right h₂ hh.1
        nlinarith only [hh.2,this]
      have := nonpos_of_mul_nonneg_right h₂ hh.1
      nlinarith only [hh.2,this]
    exact ⟨h.roots,.inl ⟨hn,by linarith only [hs,hi]⟩,h₃⟩
  have h₁ : w.P*(t-s) ≤ 0 :=
    nonpos_of_mul_nonneg_right (by rw [←mul_assoc];exact ho) (neg_neg_of_pos hp.1)
  exact ⟨h.roots,.inr hp,by linarith only [h₁,h.orient]⟩

theorem cross (w : Data) (t s : ℝ) (p : Plane) :
    wedge (vel (w.F t) p) (vel (w.F s) p) = (t-s)*(1+p.1*p.2)^2 := by
  simp [form,Chart.rect,vel,hom,wedge];ring

theorem hand (w : Data) (t : ℝ) (p : Plane) : handed (w.F t) p = tr (w.F t) p*p.2 := by
  simp [handed,jac,form,Chart.rect]

theorem Band.retreat (h : w.Band t) (ho : 0 ≤ w.slope*(t-s))
    (ha : 0 ≤ w.slope*(s-w.left)) (hb : 0 ≤ w.slope*(s-w.right)) : w.Band s := by
  have hs := h.valid.back ho ha hb
  have hu := hs.roots
  have hr (p : Plane) (hp : Tests.At (w.F t) p) (hz : vel (w.F s) p = 0)
      (hd : 0 < det (w.F s) p) (h₁ : 0 ≤ w.slope*p.2*tr (w.F s) p) (h₂ : p.2 ≠ 0) :
      Tests.Present (field (w.F s)) p := by
    by_cases he : tr (w.F s) p = 0
    · exact .inl ((field_trace _ _).trans he)
    have h₃ := lt_of_le_of_ne h₁ (mul_ne_zero (mul_ne_zero hs.slope_ne h₂) he).symm
    have ht : tr (w.F t) p = tr (w.F s) p+(t-s)*p.2 := by simp [tr,form,Chart.rect];ring
    have hh : 0 < w.slope*p.2*tr (w.F t) p := by
      rw [ht];linarith only [h₃,mul_nonneg ho (sq_nonneg p.2)]
    have h₄ : 0 < tr (w.F t) p*tr (w.F s) p := by
      apply pos_of_mul_pos_right (a:=(w.slope*p.2)^2) _ (sq_nonneg _)
      linarith only [mul_pos hh h₃]
    apply carry hp.showUp hp.zero h₄ hz hd (w.simple hu s) (w.inf hs).1
    intro K hK q hq
    constructor
    · intro hq'
      apply hK.sole hq
      obtain ⟨a,b,x,y⟩ := w.poles hu t
      rcases w.all hu hq' with rfl|rfl|rfl|rfl <;> assumption
    rw [cross,hand,←mul_assoc]
    apply mul_nonneg _ (sq_nonneg _)
    apply nonneg_of_mul_nonneg_right (a:=w.slope^2) _ (sq_pos_of_ne_zero hs.slope_ne)
    linarith only [mul_nonneg hh.le ho]
  obtain ⟨a,b,_⟩ := w.poles hu s
  obtain ⟨c,d,_⟩ := w.indices hu s
  obtain ⟨i,j⟩ := w.sides hu
  refine ⟨hs,hr w.a h.dual.top a c ?_ i.ne',hr w.b h.dual.bottom b d ?_ j.ne⟩
  · rw [rateL _ hu.A.ne',←mul_div_assoc]
    exact div_nonneg (by linarith only [mul_nonneg i.le ha]) hu.A.le
  rw [rateR _ hu.B.ne',←mul_div_assoc]
  exact div_nonneg (by linarith only [mul_nonpos_of_nonpos_of_nonneg j.le hb]) hu.B.le

end Chambers.Binest.Data
