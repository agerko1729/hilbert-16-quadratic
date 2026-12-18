import CrowdStaff261
/-! Sign and transversality of the first quantity in the positive
degree secant chart. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd
open SecPair.Base
variable {P : SecPair.Base}

def coef (x t r A : ℝ) :=
  r*((1+t)*A-2*t*(1-A-t)+x^2)+x*((1+2*t)*r^2+t+A)
theorem first_formula (P : SecPair.Base) : P.first=coef P.x P.u P.r P.a := by
  unfold first coef a SecWeak.A SecWeak.E;ring
theorem first_product (P : SecPair.Base) :
    P.first=(P.u+landing P)*P.d-P.r*P.u*(P.u+3*W₀ P-2*P.x*P.r) := by
  rw [first_formula];unfold coef landing d W₀;ring

private theorem boundary0 {t k : ℝ} (ht : 0<t) (hh : t<1) (hk : 0<k) :
    0<t*(1-(2+2*t)*k+4*(1+2*t)*k^2) := by
  apply mul_pos ht
  linarith only [sq_nonneg (1-2*k),mul_pos (sub_pos.mpr hh) hk,mul_pos ht (sq_pos_of_pos hk)]
private theorem boundary1 {t k : ℝ} (ht : 0<t) (hk : 0<k) (hu : k≤1) :
    0<1-(1+4*t-t^2)*k+4*t*(1+2*t)*k^2 := by
  rcases le_total t (1/4) with hh|hh
  · have hv : 0≤1-4*k*t := by linarith only [hh,mul_le_mul_of_nonneg_right hu ht.le]
    have hh : 0<k*t*(t+8*k*t) := by positivity
    linarith only [hh,mul_nonneg hv (sub_nonneg.mpr hu)]
  have hv : 0<16*t*(1+2*t)-(1+4*t)^2 := by linarith only [hh,sq_nonneg t]
  linarith only [sq_nonneg (2-(1+4*t)*k),mul_pos hv (sq_pos_of_pos hk),mul_pos (sq_pos_of_pos ht) hk]
private theorem leftside {t k A X : ℝ} (ht : 0<t) (ha : 0<A) (hh : A<1-t)
    (hk : 0<k) (hu : k≤1) (hX : X^2<4*t) :
    0<(t+A)*(1-k)+k*t*(t+3*(1-t-A))+k*X^2*((1+2*t)*k-1) := by
  by_cases hp : 0≤(1+2*t)*k-1
  · have hj := sub_pos.mpr hh
    have hq := sub_nonneg.mpr hu
    positivity
  have hv : 0<(t+A)*(1-k)+k*t*(t+3*(1-t-A))+4*k*t*((1+2*t)*k-1) := by
    have hs : t<1 := by linarith only [ha,hh]
    apply pos_of_mul_pos_right (a:=1-t) _ (sub_nonneg.mpr hs.le)
    linarith only [mul_pos (sub_pos.mpr hh) (boundary0 ht hs hk),mul_pos ha (boundary1 ht hk hu)]
  linarith only [hv,mul_pos (mul_pos hk (sub_pos.mpr hX)) (neg_pos.mpr (lt_of_not_ge hp))]

theorem Lobe.negative_root (h : Lobe P) (hd : 0≤P.d) (hr : P.r<0) : 0<P.first := by
  have hx : 0<P.x := by unfold d at hd;linarith only [hd,hr]
  let k := -P.r/P.x
  have hk : 0<k := div_pos (neg_pos.mpr hr) hx
  have he : P.r= -k*P.x := by unfold k;field_simp
  have hv : k≤1 := (div_le_one hx).mpr (by unfold d at hd;linarith only [hd])
  rw [first_formula,coef,he]
  linarith only [mul_pos hx (leftside h.up h.peg h.radial hk hv h.definite)]

theorem Lobe.rightward (h : Lobe P) (hd : 0<P.d) (hf : P.first≤0) : 0<P.r := by
  rcases lt_trichotomy P.r 0 with hr|hr|hr
  · exact ((h.negative_root hd.le hr).not_ge hf).elim
  · rw [first_formula,coef,hr] at hf
    unfold d at hd;rw [hr,add_zero] at hd
    linarith only [hf,mul_pos hd (add_pos h.up h.peg)]
  exact hr

theorem Lobe.behind (h : Lobe P) (hr : 0<P.r) (hd : 0≤P.d)
    (ha : landing P≤0) : P.first<0 := by
  have he : P.x*P.r<0 := by unfold landing at ha;linarith only [ha,h.peg]
  have hx := neg_of_mul_neg_left he hr.le
  have hb : 1<P.u+3*W₀ P-2*P.x*P.r := by unfold landing W₀ at *;linarith only [ha,h.radial,h.peg]
  have hv : P.d<P.r := by unfold d;linarith only [hx]
  rw [first_product]
  linarith only [mul_nonpos_of_nonpos_of_nonneg ha hd,mul_lt_mul_of_pos_left hv h.up,
    mul_lt_mul_of_pos_left hb (mul_pos hr h.up)]

def Edge (P : SecPair.Base) := Lobe P ∧ 0<P.d ∧ P.first=0
theorem Edge.side (h : Edge P) : 0<P.r ∧ 0<landing P ∧ 0<P.slope := by
  have hr := h.1.rightward h.2.1 h.2.2.le
  exact ⟨hr,lt_of_not_ge (fun he=>(h.1.behind hr h.2.1.le he).ne h.2.2),
    add_pos h.2.1 (mul_pos (mul_pos (by norm_num) hr) h.1.up)⟩
end Chambers.Fence.Crowd
