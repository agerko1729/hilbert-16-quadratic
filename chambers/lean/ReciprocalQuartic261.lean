import ReciprocalPoly261
import ReciprocalMark261
import ChartQuartic261

/-! Algebraic version of the gain certificate in terms of the
quartic of the rectangular chart. -/
open Set
noncomputable section
namespace Chambers.Chart.Gain
variable {f : Coeff} {i A B e v : ℝ}

theorem reciprocal (x : ℝ) : (f 6)^2*R f x = quartic f (-f 6*x) := by
  unfold R quartic;ring

theorem coefficient (hi : i^2 = 1)
    (hq : ∀ x, quartic f (-i*x) = f 3*(x-A)*(x+B)*(x^2+e*x+v)) :
    i*f 1 = f 3*(A-B-e) := by
  have h₁ := hq 1
  have h₂ := hq (-1)
  have h₃ := hq 2
  have h₄ := hq (-2)
  unfold quartic at *
  rcases sq_eq_one_iff.mp hi with rfl|rfl <;> linarith only [h₁,h₂,h₃,h₄]

theorem from_quartic (hf : Rect f) (hk : 1 < f 3) (ha : f 6 ≠ 0) (hi : i^2 = 1)
    (hA : 0 < A) (hB : 0 < B) (he : 0 ≤ e)
    (hT : 0 < i*tr f (pt (f 6) (-i*A)))
    (hQ : ∀ x, quartic f (-i*x) = f 3*(x-A)*(x+B)*(x^2+e*x+v))
    (hS : ∀ x, 0 < x → 0 < x^2+e*x+v)
    (hM : (2*f 3+1)*v ≤ ((f 3+1)*A+f 3*(B+e))*(A+e)) : Certificate f (i/f 6) := by
  have hh := coefficient hi hQ
  have hin : i ≠ 0 := by intro h; simp [h] at hi
  have hk' := zero_lt_one.trans hk
  let n := (f 3+1)*A+f 3*(B+e)
  let a := A*(i*tr f (pt (f 6) (-i*A)))
  have hd : 0 < n := by unfold n;positivity
  refine certificate (div_ne_zero hin ha) ha hk hA (show 0 < a from mul_pos hA hT)
    (div_pos hk' (sq_pos_of_ne_zero ha)) (c:=1) zero_le_one hB (by positivity) hd hS ?_ ?_ hM
  · intro x
    unfold a n T
    rw [hf.trace]
    unfold pt;dsimp only
    rcases sq_eq_one_iff.mp hi with rfl|rfl <;> field_simp <;> linear_combination (x-A)*hh
  intro x
  apply mul_left_cancel₀ (pow_ne_zero 2 ha)
  rw [reciprocal,show -f 6*(i/f 6*x) = -i*x by field_simp,hQ]
  field_simp

theorem three_others (hf : Rect f) (hk : 1 < f 3) (ha : f 6 ≠ 0) (hi : i^2 = 1)
    {C D : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hT : 0 < i*tr f (pt (f 6) (-i*A)))
    (hQ : ∀ x, quartic f (-i*x) = f 3*(x-A)*(x+B)*(x+C)*(x+D)) :
    Certificate f (i/f 6) := by
  have hk' := zero_lt_one.trans hk
  apply from_quartic (v:=C*D) hf hk ha hi hA hB (add_pos hC hD).le hT
    (by intro x;rw [hQ];ring) (by intro x hx;positivity)
  have hu := mul_nonneg hk'.le (sq_nonneg (C-D))
  have hv : 0 < (2*f 3-1)*(C*D) := mul_pos (by linarith only [hk]) (mul_pos hC hD)
  have hw : 0 < ((f 3+1)*A+f 3*B)*(A+(C+D))+f 3*(C+D)*A := by positivity
  linarith only [hu,hv,hw]

end Chambers.Chart.Gain
