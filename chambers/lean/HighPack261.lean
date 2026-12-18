import HighJoin261

/-! Continuous extraction of the data near a generic
coincidence, using the two simple roots as markers. -/
open Set
noncomputable section
namespace Chambers.Chart.Pair
open Chambers.Affine Wheel
variable {f : Coeff} {A B : ℝ}
def unscale (f : Coeff) : Matrix2 := ((1,0),(0,f 6))
def wrap (f : Coeff) := rect (f 0) (f 1) (f 2*f 6) (f 3) (f 4*f 6) (f 5*(f 6)^2) 1

theorem push_wrap (h : Rect f) (ha : f 6 ≠ 0) : Pushes (unscale f) 0 (wrap f) f := by
  refine ⟨by simpa [determinant,wedge,unscale] using ha,?_⟩
  intro z; rw [ext_apply,smul_zero,add_zero]
  obtain ⟨a,b,c,d,e⟩ := h
  ext <;> simp [pairH,hom,wrap,rect,act,unscale,a,b,c,d,e] <;> ring

theorem unscale_point (f : Coeff) (x : ℝ) : act (unscale f) (pt 1 x)+0 = pt (f 6) x := by
  ext <;> simp [unscale,act,pt];ring

def mid (f : Coeff) (A B : ℝ) := (f 3*(A-B)-f 1)/(2*f 3)
def pack (f : Coeff) (A B : ℝ) : Data :=
  ⟨f 3,A,B,mid f A B,-f 5*(f 6)^2/(f 3*A*B)-(mid f A B)^2,
    f 4*f 6-A*((f 3+1)*A+f 3*(B+2*mid f A B))⟩

theorem unpack (hk : f 3 ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0) (he : A+B ≠ 0)
    (hl : quartic f (-A) = 0) (hr : quartic f B = 0) : (pack f A B).F = wrap f := by
  let a := pack f A B
  have hm : a.m = f 4*f 6 := by unfold a Data.m pack;dsimp only;ring
  have hc : a.C = f 5*(f 6)^2 := by
    unfold a Data.C Data.H pack;dsimp only; field_simp;ring
  have hq : a.Q = f 1 := by unfold a Data.Q pack mid; dsimp only; field_simp;ring
  have ht (x : ℝ) (hx : x ≠ 0) (h : quartic f x = 0) (hu : x = -A ∨ x = B) :
      (a.P-f 0)*x = a.E-f 2*f 6 := by
    have hb : quartic a.F x = 0 := by
      rw [a.poly]
      change f 3*(x+A)*(x-B)*a.S x = 0
      rcases hu with rfl|rfl <;> simp
    rw [Data.F,rect_q,hm,hc,hq] at hb
    unfold quartic at h
    rw [show a.k = f 3 from rfl] at hb
    apply mul_right_cancel₀ hx
    linear_combination hb-h
  have hv := ht (-A) (neg_ne_zero.mpr hA) hl (.inl rfl)
  have hw := ht B hB hr (.inr rfl)
  have hp : a.P = f 0 := sub_eq_zero.mp ((mul_eq_zero.mp
    (show (a.P-f 0)*(A+B) = 0 by linarith only [hw,hv])).resolve_right he)
  have hE : a.E = f 2*f 6 := by rw [hp] at hw;linarith only [hw]
  change a.F = wrap f
  rw [Data.F,hm,hc,hq,hp,hE];rfl

namespace Data
variable (a : Data) {x : ℝ}

theorem derive (t : ℝ) : derivQ a.F t = a.k*((2*t+a.A-a.B)*a.S t+
    2*(t+a.A)*(t-a.B)*(t-a.W)) := by
  simp [derivQ,F,rect,P,Q,E,H,S];ring

theorem crash (hk : 1 < a.k) (hx : x ≠ -a.A) (hy : x ≠ a.B)
    (hr : quartic a.F x = 0) (hs : derivQ a.F x = 0) : a.W = x ∧ a.h = 0 := by
  have h₁ := (zero_lt_one.trans hk).ne'
  have h₂ : x+a.A ≠ 0 := by intro h;apply hx;linarith only [h]
  have h₃ := sub_ne_zero.mpr hy
  rw [poly] at hr
  have hv := (mul_eq_zero.mp hr).resolve_left (mul_ne_zero (mul_ne_zero h₁ h₂) h₃)
  rw [derive,hv,mul_zero,zero_add] at hs
  have hu := (mul_eq_zero.mp hs).resolve_left h₁
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero h₂) h₃))
  exact ⟨he.symm,by simpa [S,he] using hv⟩

theorem zero_height (hk : 1 < a.k) (hc : a.C < 0) (hh : a.h = 0) (ho : 0 < a.A+a.B) :
    0 < a.A ∧ 0 < a.B := by
  have he : 0 < a.k*a.H*(a.A*a.B) := by unfold C at hc;linarith only [hc]
  have hv : 0 ≤ a.H := by unfold H;rw [hh,add_zero];exact sq_nonneg _
  rcases mul_pos_iff.mp (pos_of_mul_pos_right he (mul_nonneg (zero_lt_one.trans hk).le hv)) with hh|hh
  · exact hh
  exact ((add_neg hh.1 hh.2).not_ge ho.le).elim

theorem realheight (hf : SimpleZeros a.F) (hc : a.C < 0)
    (ha : ∀ q, vel a.F q = 0 → q = a.L ∨ q = a.R) : 0 < a.h := by
  by_contra! hh
  let x := a.W+Real.sqrt (-a.h)
  have hr : a.S x = 0 := by unfold S x; linarith only [Real.sq_sqrt (neg_nonneg.mpr hh)]
  have he : quartic a.F x = 0 := by rw [a.poly,hr,mul_zero]
  have hx : x ≠ 0 := by
    intro hz;rw [hz,Data.F,rect_q] at he
    linarith only [he,hc]
  have hb := (a.rectangular.root hx).mpr he
  have hd := (a.rectangular.determinant hx he).symm.trans_ne (mul_ne_zero hx (hf _ hb))
  apply hd
  rw [a.derive,hr,mul_zero,zero_add]
  rcases ha _ hb with he|he
  · rw [show x = -a.A from congrArg Prod.fst he];simp
  rw [show x = a.B from congrArg Prod.fst he];simp

theorem rates (ha : a.A ≠ 0) (hb : a.B ≠ 0) :
    tr a.F a.L*a.A = a.d ∧ tr a.F a.R*a.B = a.D := by
  unfold F; rw [rect_tr,rect_tr]
  unfold L R pt Q m D; dsimp only
  constructor <;> field_simp <;> ring

end Data
end Chambers.Chart.Pair
