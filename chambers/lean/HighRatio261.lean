import HighPair261
import ReciprocalCap261

/-! Monotone-ratio estimate for the capped Lyapunov gain. -/
open Set
noncomputable section
namespace Chambers.Chart.Pair.Data
variable (a : Data)

def n := (a.k+1)*a.A+a.k*(a.B+2*a.W)
def l := 2*a.k+1
def u (x : ℝ) := a.k*Gain.H a.F x*(x+a.B)
def w (x : ℝ) := a.l*x+a.n
def rel := a.w a.A/(a.u a.A*a.S (-a.A))

theorem u_pos (h : a.Good) {x : ℝ} (hx : 0 < x) : 0 < a.u x :=
  mul_pos (mul_pos (zero_lt_one.trans h.k) (Real.rpow_pos_of_pos (sq_pos_of_pos hx) _)) (add_pos hx h.B)
theorem u_le (h : a.Good) {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) : a.u x ≤ a.u y := by
  have hm : 0 ≤ Gain.m a.F := by unfold Gain.m;rw [id3];linarith only [h.k]
  have hb := Real.rpow_le_rpow (sq_nonneg x) (pow_le_pow_left₀ hx.le hy 2) hm
  have hk := (zero_lt_one.trans h.k).le
  exact mul_le_mul (mul_le_mul_of_nonneg_left hb hk) (add_le_add_left hy a.B)
    (add_pos hx h.B).le (mul_nonneg hk (Real.rpow_nonneg (sq_nonneg y) _))
theorem S_pos (h : a.Good) (x : ℝ) : 0 < a.S x := add_pos_of_nonneg_of_pos (sq_nonneg _) h.h
theorem w_pos (h : a.Good) (hn : 0 < a.n) {x : ℝ} (hx : 0 < x) : 0 < a.w x :=
  add_pos (mul_pos (by unfold l;linarith only [h.k]) hx) hn

theorem rel_pos (h : a.Good) (hn : 0 < a.n) : 0 < a.rel :=
  div_pos (a.w_pos h hn h.A) (mul_pos (a.u_pos h h.A) (a.S_pos h _))
theorem balance (h : a.Good) : a.rel*(a.u a.A*a.S (-a.A)) = a.w a.A :=
  div_mul_cancel₀ _ (mul_ne_zero (a.u_pos h h.A).ne' (a.S_pos h _).ne')

theorem test (q x : ℝ) :
    Gain.test a.F q x = a.d+(x-a.A)*(q*a.u x*a.S (-x)-a.w x) := by
  have hr := Gain.reciprocal (f:=a.F) x
  rw [id6] at hr
  simp only [one_pow,one_mul,neg_one_mul,a.poly] at hr
  unfold Gain.test;rw [hr]
  have ht : Gain.T a.F x = a.d-(x-a.A)*a.w x := by
    simp [Gain.T,F,rect,Q,m,w,n,l];ring
  rw [ht];unfold u;ring

structure Margin : Prop where
  n : 0 < a.n
  W : -a.A < a.W
  head : a.l*a.h ≤ (a.n-a.l*a.W)*(a.A+a.W)
  tail : a.l*a.A*a.h ≤ a.n*(a.A+a.W)^2

theorem large (h : a.Good) (hm : a.Margin) {x : ℝ} (hx : 0 < x) (hr : -a.W ≤ x) :
    0 < Gain.test a.F a.rel x := by
  have h₁ : 0 ≤ (x-a.A)*(a.u x-a.u a.A) := by
    rcases le_total a.A x with he|he
    · exact mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr (a.u_le h h.A he))
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr he) (sub_nonpos.mpr (a.u_le h hx he))
  have h₂ : 0 ≤ (x-a.A)*(a.S (-x)*a.w a.A-a.S (-a.A)*a.w x) := by
    have ht := mul_nonneg (a.w_pos h hm.n h.A).le (show 0 ≤ x+a.W by linarith only [hr])
    have hu := mul_nonneg (sq_nonneg (x-a.A)) (add_nonneg ht (sub_nonneg.mpr hm.head))
    unfold S w at hu ⊢
    linarith only [hu]
  have hn := mul_pos (a.u_pos h h.A) (a.S_pos h (-a.A))
  rw [test]
  apply pos_of_mul_pos_left _ hn.le
  rw [show (a.d+(x-a.A)*(a.rel*a.u x*a.S (-x)-a.w x))*(a.u a.A*a.S (-a.A)) =
    a.d*(a.u a.A*a.S (-a.A))+(x-a.A)*(a.w a.A*a.u x*a.S (-x)-a.w x*a.u a.A*a.S (-a.A)) by
      linear_combination (x-a.A)*a.u x*a.S (-x)*(a.balance h)]
  linarith only [mul_pos h.d hn,mul_nonneg (a.u_pos h h.A).le h₂,
    mul_nonneg (mul_pos (a.w_pos h hm.n h.A) (a.S_pos h (-x))).le h₁]

theorem small (h : a.Good) (hm : a.Margin) {x q : ℝ} (hx : 0 < x) (hr : x ≤ -a.W)
    (hq : q*a.S (-x) = a.rel*a.h) :
    2*(-a.W-x)*x < Gain.test a.F q x := by
  have hv : x ≤ a.A := by linarith only [hr,hm.W]
  have hu : a.rel*a.h*a.u a.A ≤ a.n := by
    apply le_of_mul_le_mul_right _ (a.S_pos h (-a.A))
    have hb := congrArg (fun z : ℝ => z*a.h) (a.balance h)
    unfold S w at hb
    unfold S
    linarith only [hb,hm.tail]
  have hk : q*a.u x*a.S (-x) ≤ a.n := by
    rw [mul_right_comm,hq]
    exact (mul_le_mul_of_nonneg_left (a.u_le h hx hv) (mul_pos (a.rel_pos h hm.n) h.h).le).trans hu
  have he : 2*x ≤ a.w x-q*a.u x*a.S (-x) := by
    unfold w l
    linarith only [hk,hx,mul_pos (sub_pos.mpr h.k) hx]
  rw [test]
  linarith only [h.d,mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hv),
    mul_pos (show 0 < a.A+a.W by linarith only [hm.W]) hx]

end Chambers.Chart.Pair.Data
