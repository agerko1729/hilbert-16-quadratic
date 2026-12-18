import Trine261

/-! Contract the gaps from the two outer negative roots to
the innermost one in reciprocal coordinates. -/
open Set Function
noncomputable section
namespace Chambers.Trine.Data
variable (w : Data)
def shrink (t : ℝ) : Data := {w with A:=w.C+t*(w.A-w.C),B:=w.C+t*(w.B-w.C),d:=t*w.d}
def P (x : ℝ) := x+w.A
def B₁ (x : ℝ) := x+w.B
def H (x : ℝ) := Real.sqrt (w.P x*w.B₁ x)
def C₁ (x : ℝ) := w.k-1+x/2*(1/w.P x+1/w.B₁ x)
def J (x u : ℝ) := w.U₂ x / w.H x+w.C₁ x*u
def E (x u : ℝ) (p q d : ℝ) :=
  p*(x+2*(w.k+1)*w.A+w.N-w.d/w.P x+x*u*w.H x/(w.P x)^2)+
  q*(w.P x/w.B₁ x*(x-w.N-2*w.k*w.B)-w.d/w.B₁ x+x*u*w.H x/(w.B₁ x)^2)+2*d
def bounds := 1 < w.k ∧ w.B < w.A ∧ w.C < w.B ∧ 0 < w.C ∧ 0 < w.v ∧ 0 < w.d

theorem shrink_one : w.shrink 1=w := by simp [shrink]
variable {w}
theorem Good.bounds (h : w.Good) : w.bounds := ⟨h.k,h.hA,h.hB,h.hC,h.v,h.d⟩
namespace bounds
variable (h : w.bounds) {x t u : ℝ}
include h

theorem shrink (ht : 0 < t) : (w.shrink t).bounds := by
  obtain ⟨hk,ha,hb,hc,hv,hd⟩ := h
  refine ⟨hk,?_,lt_add_of_pos_right _ (mul_pos ht (sub_pos.mpr hb)),hc,hv,mul_pos ht hd⟩
  change w.C+t*(w.B-w.C)<w.C+t*(w.A-w.C)
  linarith only [mul_lt_mul_of_pos_left ha ht]

theorem order (hx : 0 ≤ x) : 0 < x+w.C ∧ x+w.C < w.B₁ x ∧ w.B₁ x < w.P x := by
  unfold B₁ P
  obtain ⟨_,ha,hb,hc,_⟩ := h
  exact ⟨add_pos_of_nonneg_of_pos hx hc,by linarith,by linarith⟩

theorem scale (hx : 0 ≤ x) : 0 < w.B₁ x ∧ w.B₁ x < w.H x ∧ w.H x < w.P x ∧
    (w.H x)^2=w.P x*w.B₁ x := by
  obtain ⟨hc,hb,ha⟩ := h.order hx
  have hB := hc.trans hb
  have hA := hB.trans ha
  have hh : 0 < w.H x := Real.sqrt_pos.mpr (mul_pos hA hB)
  have he : (w.H x)^2=w.P x*w.B₁ x := Real.sq_sqrt (mul_pos hA hB).le
  refine ⟨hB,(sq_lt_sq₀ hB.le hh.le).mp ?_,(sq_lt_sq₀ hh.le hA.le).mp ?_,he⟩
  · rw [he,pow_two];exact mul_lt_mul_of_pos_right ha hB
  rw [he,pow_two];exact mul_lt_mul_of_pos_left ha hA

theorem positive (hx : 0 ≤ x) : 0 < w.H x := (h.scale hx).1.trans (h.scale hx).2.1

theorem speed (hx : 0 ≤ x) (hu : -(x+w.C) ≤ u) : 0 < w.E x u (w.A-w.C) (w.B-w.C) w.d := by
  obtain ⟨hX,hB,hP⟩ := h.order hx
  obtain ⟨hL,h₁,h₂,h₃⟩ := h.scale hx
  obtain ⟨hk,ha,hb,hc,hv,hd⟩ := h
  let p := w.A-w.C
  let q := w.B-w.C
  let P := w.P x
  let L := w.B₁ x
  let H := w.H x
  have hH : 0 < H := hL.trans h₁
  have hP' : 0 < P := hH.trans h₂
  have hL' : 0 < L := hL
  have hp : 0 < p := sub_pos.mpr (hb.trans ha)
  have hq : 0 < q := sub_pos.mpr hb
  have hτ : q*(P/L) ≤ p := by
    rw [←mul_div_assoc,div_le_iff₀ hL']
    dsimp only [p,q,P,L,Data.P,Data.B₁]
    linarith only [mul_pos hX (sub_pos.mpr ha)]
  have hs : 0 ≤ u*H+P*L := by
    have hr : (x+w.C)*H ≤ L*P := mul_le_mul hB.le h₂.le hH.le hL.le
    linarith only [hr,mul_le_mul_of_nonneg_right hu hH.le]
  have hI : 0 ≤ x+x*u*H/P^2 := by
    have he : x+x*u*H/P^2 = x*(P^2+u*H)/P^2 := by field_simp
    rw [he]
    have hw : 0 ≤ P^2+u*H := by
      have hm : P*L ≤ P*P := mul_le_mul_of_nonneg_left hP.le hP'.le
      linarith only [hm,hs]
    exact div_nonneg (mul_nonneg hx hw) (sq_nonneg _)
  have hII : 0 ≤ P/L*x+x*u*H/L^2 := by
    have he : P/L*x+x*u*H/L^2 = x*(u*H+P*L)/L^2 := by field_simp;ring
    rw [he];exact div_nonneg (mul_nonneg hx hs) (sq_nonneg _)
  have hr : 0 < (w.k+1)*w.A-w.k*w.B := by
    linarith only [mul_pos (zero_lt_one.trans hk) (sub_pos.mpr ha),hc.trans (hb.trans ha)]
  have hm : 0 < w.N+2*w.k*w.B := by
    unfold N
    linarith only [mul_pos (add_pos (zero_lt_one.trans hk) zero_lt_one) (hc.trans (hb.trans ha)),
      mul_pos (zero_lt_one.trans hk) (add_pos hv (sub_pos.mpr hb))]
  have hp' : p < P := by unfold p P Data.P;linarith only [hX]
  have hq' : q < L := by unfold q L B₁;linarith only [hX]
  have hI' : p*(w.d/P) ≤ w.d := by rw [←mul_div_assoc,div_le_iff₀ hP'];linarith only [mul_lt_mul_of_pos_right hp' hd]
  have hII' : q*(w.d/L) ≤ w.d := by rw [←mul_div_assoc,div_le_iff₀ hL'];linarith only [mul_lt_mul_of_pos_right hq' hd]
  change 0 < p*(x+2*(w.k+1)*w.A+w.N-w.d/P+x*u*H/P^2)+
    q*(P/L*(x-w.N-2*w.k*w.B)-w.d/L+x*u*H/L^2)+2*w.d
  linarith only [mul_nonneg hp.le hI,mul_nonneg hq.le hII,hI',hII',mul_pos hp hr,
    mul_le_mul_of_nonneg_right hτ hm.le]

end bounds
end Chambers.Trine.Data