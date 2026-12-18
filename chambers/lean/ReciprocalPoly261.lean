import ReciprocalNo261

/-! A monotone-ratio certificate, reduced to a polynomial
inequality at the abscissa of the only positive-side root. -/

open Set
noncomputable section
namespace Chambers.Chart.Gain
variable {f : Coeff}

theorem certificate {i j : ℝ} (hi : i ≠ 0) (hj : j ≠ 0) (hk : 1 < f 3) {A a b c d e l n v : ℝ}
    (hA : 0 < A) (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hd : 0 < d) (hl : 0 < l) (hn : 0 < n)
    (hs : ∀ x : ℝ, 0 < x → 0 < x^2+e*x+v)
    (ht : ∀ x : ℝ, j*T f (i*x) = a-(x-A)*(l*x+n))
    (hr : ∀ x : ℝ, R f (i*x) = b*(x-A)*(c*x+d)*(x^2+e*x+v))
    (hu : l*v ≤ n*(A+e)) : Certificate f i := by
  let s := fun x : ℝ => x^2+e*x+v
  let u := fun x : ℝ => H f x * (c*x+d)
  let w := fun x : ℝ => l*x+n
  have hm : 0 ≤ m f := by unfold m;linarith
  have hp (x : ℝ) (hx : 0 < x) : 0 < u x := by
    unfold u H
    exact mul_pos (Real.rpow_pos_of_pos (sq_pos_of_pos hx) _) (by positivity)
  have hw : 0 < w A := by unfold w;positivity
  have hμ (x y : ℝ) (hx : 0 < x) (hy : x ≤ y) : u x ≤ u y := by
    have hy' := hx.trans_le hy
    have hx' := pow_le_pow_left₀ hx.le hy 2
    have h₁ := Real.rpow_le_rpow (sq_nonneg x) hx' hm
    have h₂ : c*x+d ≤ c*y+d := add_le_add_left (mul_le_mul_of_nonneg_left hy hc) _
    exact mul_le_mul h₁ h₂ (by positivity) (Real.rpow_nonneg (sq_nonneg y) _)
  let q := w A / (b*u A*s A)
  have hg : 0 < b*u A*s A := mul_pos (mul_pos hb (hp A hA)) (hs A hA)
  have hi' : H f i ≠ 0 := (Real.rpow_pos_of_pos (sq_pos_of_ne_zero hi) _).ne'
  let q' := q/(j*H f i)
  have heq : q'*(j*H f i) = q := div_mul_cancel₀ _ (mul_ne_zero hj hi')
  refine ⟨q',j,div_ne_zero (div_pos hw hg).ne' (mul_ne_zero hj hi'),?_⟩
  intro y hy
  let x := y/i
  have hx : 0 < x := div_pos_iff.mpr (mul_pos_iff.mp (by rwa [mul_comm]))
  have hiy : y = i*x := (mul_div_cancel₀ y hi).symm
  rw [hiy]
  have hV : 0 ≤ (x-A)*(u x-u A) := by
    rcases le_total A x with h|h
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hμ _ _ hA h))
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (hμ _ _ hx h))
  have hS : 0 ≤ (x-A)*(s x*w A-s A*w x) := by
    have hq : 0 ≤ l*x*A+n*x+(n*(A+e)-l*v) := by positivity
    have hh := mul_nonneg (sq_nonneg (x-A)) hq
    unfold s w;linarith only [hh]
  have hG : 0 ≤ (x-A)*(w A*u x*s x-w x*u A*s A) := by
    have hy : 0 < s x := hs x hx
    linarith only [mul_nonneg (mul_pos hw hy).le hV,mul_nonneg (hp _ hA).le hS]
  have he : q*(b*u A*s A) = w A := div_mul_cancel₀ _ hg.ne'
  have hh : j*test f q' (i*x) = a+(x-A)*(q*b*u x*s x-w x) := by
    have hh : H f (i*x) = H f i*H f x := by
      unfold H;rw [mul_pow,Real.mul_rpow (sq_nonneg _) (sq_nonneg _)]
    unfold test; rw [mul_add,ht,hr,hh]
    unfold u s w
    linear_combination H f x*b*(x-A)*(c*x+d)*(x^2+e*x+v)*heq
  rw [hh]
  apply pos_of_mul_pos_left _ hg.le
  rw [show (a+(x-A)*(q*b*u x*s x-w x)) * (b*u A*s A) =
      a*(b*u A*s A)+b*(x-A)*(w A*u x*s x-w x*u A*s A) by
    linear_combination b*(x-A)*u x*s x*he]
  linarith only [mul_pos ha hg,mul_nonneg hb.le hG]

theorem positive (hk : 1 < f 3) {A a b c d e l n v : ℝ}
    (hA : 0 < A) (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hd : 0 < d) (hl : 0 < l) (hn : 0 < n)
    (hs : ∀ x : ℝ, 0 < x → 0 < x^2+e*x+v)
    (ht : ∀ x : ℝ, T f x = a-(x-A)*(l*x+n))
    (hr : ∀ x : ℝ, R f x = b*(x-A)*(c*x+d)*(x^2+e*x+v))
    (hu : l*v ≤ n*(A+e)) : Certificate f 1 := by
  exact certificate (j:=1) (by norm_num) one_ne_zero hk hA ha hb hc hd hl hn hs (by simpa using ht) (by simpa using hr) hu

end Chambers.Chart.Gain
