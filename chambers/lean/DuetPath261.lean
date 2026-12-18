import DuetGood261

/-! Collapse the free linear coefficient, then the transverse
shears, and finally interpolate the three remaining coefficients. -/
open Set
noncomputable section
namespace Chambers.Duet.Row
variable {w : Row} {t : ℝ}

theorem cont {f : ℝ → Row} (h₁ : Continuous (fun t => (f t).u)) (h₂ : Continuous (fun t => (f t).e))
    (h₃ : Continuous (fun t => (f t).m)) (h₄ : Continuous (fun t => (f t).k))
    (h₅ : Continuous (fun t => (f t).h)) (h₆ : Continuous (fun t => (f t).r))
    (h₇ : Continuous (fun t => (f t).B)) : Continuous (fun t => (f t).form) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [form,shiftY] <;> fun_prop

def slide (w : Row) (t : ℝ) : Row := {w with B := t*w.B}
def flat (w : Row) (t : ℝ) : Row := ⟨w.u,w.e,t*w.m,t*w.k,t*w.h,w.r,0⟩
def base (a b c : ℝ) : Row := ⟨a,b,0,0,0,c,0⟩
def small := base 1 (-2) 1
def large := base 2 (-1) (-1)

theorem shrink (ht : t ∈ Icc 0 1) (x : ℝ) : (t*x)^2 ≤ x^2 := by
  have he : t^2 ≤ 1 := by nlinarith only [ht.2,ht.1]
  nlinarith only [mul_le_mul_of_nonneg_right he (sq_nonneg x)]

theorem Good.slide (h : Good w) (ht : t ∈ Icc 0 1) : Good (w.slide t) := by
  refine ⟨⟨h.pos,h.neg,h.low,h.high,h.angle⟩,?_⟩
  rcases h.test with hc|hc
  · exact .inl hc
  right
  change (t*w.B)^2-4*w.A*w.C < 0
  unfold D at hc
  linarith only [hc,shrink ht w.B]

theorem Good.flat (h : Good w) (ht : t ∈ Icc 0 1) : Good (w.flat t) := by
  apply Shape.balanced _ rfl
  have hm : (t*w.m)^2 < 1 := (shrink ht _).trans_lt
    (by nlinarith only [mul_pos (sub_pos.mpr h.high) (sub_pos.mpr h.low)])
  refine ⟨h.pos,h.neg,?_,?_,?_⟩
  · change -1 < t*w.m; nlinarith only [hm,sq_nonneg (1+t*w.m)]
  · change t*w.m < 1; nlinarith only [hm,sq_nonneg (1-t*w.m)]
  have he : (w.flat t).H = (t*(w.e*w.k-w.h))^2+4*w.V*w.r := by unfold H V Row.flat; ring
  rw [he]
  have hh := h.angle
  unfold H at hh
  linarith only [hh,shrink ht (w.e*w.k-w.h)]

theorem Good.collapse (h : Good w) : JoinedIn U w.form (base w.u w.e w.r).form := by
  have h₁ : JoinedIn U (w.slide 0).form w.form := by
    have hc : Continuous (fun t => (w.slide t).form) := by apply cont <;> unfold Row.slide <;> fun_prop
    apply JoinedIn.ofLine hc.continuousOn rfl (by simp [Row.slide])
    rintro _ ⟨t,ht,rfl⟩; exact (h.slide ht).regular
  have h₂ : JoinedIn U (base w.u w.e w.r).form (w.slide 0).form := by
    have hc : Continuous (fun t => (w.flat t).form) := by apply cont <;> unfold Row.flat <;> fun_prop
    apply JoinedIn.ofLine hc.continuousOn (by simp [Row.flat,base]) (by simp [Row.flat,Row.slide])
    rintro _ ⟨t,ht,rfl⟩; exact (h.flat ht).regular
  exact (h₂.trans h₁).symm

theorem base_good {a b c : ℝ} (ha : 0 < a) (hb : b < 0) (hc : (b+a)*c < 0) :
    Good (base a b c) := by
  apply Shape.balanced _ rfl
  refine ⟨ha,hb,by simp [base],by simp [base],?_⟩
  unfold H V base
  nlinarith only [hc]

theorem small_good : Good small := base_good (by norm_num) (by norm_num) (by norm_num)
theorem large_good : Good large := base_good (by norm_num) (by norm_num) (by norm_num)

theorem mix_neg {x y : ℝ} (hx : x < 0) (hy : y < 0) (ht : t ∈ Icc 0 1) :
    (1-t)*x+t*y < 0 := by
  linarith only [mix_pos (neg_pos.mpr hx) (neg_pos.mpr hy) ht]

theorem Good.line (h : Good w) (a b c : ℝ) (ha : 0 < a) (hb : b < 0)
    (hc : (b+a)*c < 0) (hs : 0 < (b+a)*w.V) : JoinedIn U w.form (base a b c).form := by
  apply h.collapse.trans
  let F := fun t : ℝ => base ((1-t)*w.u+t*a) ((1-t)*w.e+t*b) ((1-t)*w.r+t*c)
  have hF : Continuous (fun t => (F t).form) := by apply cont <;> unfold F base <;> fun_prop
  apply JoinedIn.ofLine hF.continuousOn (by simp [F]) (by simp [F])
  rintro _ ⟨t,ht,rfl⟩
  have hh := h.angle
  unfold H at hh
  have hw : w.V*w.r < 0 := by nlinarith only [hh,sq_nonneg (w.e*w.k-w.h)]
  apply Good.regular
  apply base_good (mix_pos h.pos ha ht) (mix_neg h.neg hb ht)
  rw [show (1-t)*w.e+t*b+((1-t)*w.u+t*a) = (1-t)*w.V+t*(b+a) by unfold V; ring]
  rcases mul_pos_iff.mp hs with h'|h'
  · exact mul_neg_of_pos_of_neg (mix_pos h'.2 h'.1 ht)
      (mix_neg (neg_of_mul_neg_right hw h'.2.le) (neg_of_mul_neg_right hc h'.1.le) ht)
  exact mul_neg_of_neg_of_pos (mix_neg h'.2 h'.1 ht)
    (mix_pos (pos_of_mul_neg_right hw h'.2.le) (pos_of_mul_neg_right hc h'.1.le) ht)

theorem Good.joined (h : Good w) : JoinedIn U w.form small.form ∨ JoinedIn U w.form large.form := by
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul h.toShape.sign.ne) with hs|hs
  · exact .inl (h.line 1 (-2) 1 (by norm_num) (by norm_num) (by norm_num) (by linarith only [hs]))
  exact .inr (h.line 2 (-1) (-1) (by norm_num) (by norm_num) (by norm_num) (by linarith only [hs]))

end Chambers.Duet.Row
