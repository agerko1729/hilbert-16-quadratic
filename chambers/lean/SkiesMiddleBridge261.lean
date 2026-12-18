import SkiesMiddleStrict261

/-! The oblique angular directions of the central chart. -/
open Set Function
noncomputable section
namespace Chambers.Skies.Median
open Chambers.Affine Chart Wheel Trine
variable (w : Data)
def area := w.k*w.A*w.B*w.C*w.v
def poly (z : ℝ) := (w.k-1)*z^2+w.m*z-area w
structure Pole where
  z : ℝ
  σ : ℝ
  hs : σ=1 ∨ σ= -1
  hs' : 0<σ*z
  test : poly w z=0

theorem poly_B : poly w (w.A*w.B)=w.A*w.B*(hi w).δ := by unfold poly area Mast.δ hi;ring
theorem poly_W : poly w (-w.v*w.B)= -w.v*w.B*(lo w).δ := by unfold poly area Mast.δ lo;ring

variable {w}
theorem area_pos (h : w.Roots) : 0<area w := mul_pos (mul_pos (mul_pos (mul_pos h.posK h.posA) h.posB) h.hC) h.v
theorem area_eq (h : w.Roots) : w.f 5= -area w := by
  have he := congrArg Prod.fst (h.high_move ((0,1),0))
  simp [hom,Data.arcSplit,Data.arcBridge,Data.arcQ] at he
  unfold area;linarith only [he]
theorem choice (h : w.Roots) (σ : ℝ) (hs : σ=1 ∨ σ= -1) : ∃p : Pole w,p.σ=σ := by
  let k := w.k-1
  have hk : 0<k := sub_pos.mpr h.k
  let q := Real.sqrt (w.m^2+4*k*area w)
  have he := area_pos h
  have hq : q^2=w.m^2+4*k*area w := Real.sq_sqrt (by positivity)
  have hv : |w.m|<q := by
    apply (sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs,hq];exact lt_add_of_pos_right _ (by positivity)
  let z := (σ*q-w.m)/(2*k)
  have hz : 0<σ*z := by
    unfold z;rcases hs with hs|hs
    · rw [hs,one_mul,one_mul];exact div_pos (sub_pos.mpr ((le_abs_self _).trans_lt hv)) (by positivity)
    rw [hs,neg_one_mul,neg_one_mul,neg_pos]
    exact div_neg_of_neg_of_pos (by linarith only [hv,neg_le_abs w.m]) (by positivity)
  have ht : poly w z=0 := by
    change k*z^2+w.m*z-area w=0
    unfold z;field_simp
    rcases hs with hs|hs <;> rw [hs] <;> linarith only [hq]
  exact ⟨⟨z,σ,hs,hz,ht⟩,rfl⟩

namespace Pole
variable (p : Pole w) (h : w.Roots)
def j := (w.k-1)*p.z+w.m
def l := w.k*p.z+p.j
def tilt := p.z/p.l
theorem σsq : p.σ^2=1 := by rcases p.hs with he|he <;> rw [he] <;> norm_num
theorem prod : p.j*p.z=area w := by have hh := p.test;unfold poly at hh;unfold j;linarith only [hh]
theorem factor (x : ℝ) : poly w x=(x-p.z)*((w.k-1)*x+p.j) := by unfold poly;rw [←p.prod];unfold j;ring
include h
theorem join : 0<p.σ*p.j := by
  apply pos_of_mul_pos_left _ p.hs'.le
  rw [show p.σ*p.j*(p.σ*p.z)=p.σ^2*(p.j*p.z) by ring,p.σsq,one_mul,p.prod]
  exact area_pos h
theorem large : 0<p.σ*p.l := by unfold l;linarith only [p.join h,mul_pos h.posK p.hs']
theorem nonzero : p.l≠0 := right_ne_zero_of_mul (p.large h).ne'
theorem t_eq : p.tilt*p.l=p.z := div_mul_cancel₀ _ (p.nonzero h)
theorem tpos : 0<p.tilt := by
  apply pos_of_mul_pos_left _ (p.large h).le
  linarith only [p.hs',congrArg (p.σ*·) (p.t_eq h)]
theorem short : w.k*p.tilt<1 := by
  apply lt_of_mul_lt_mul_right _ (p.large h).le
  have he := congrArg ((p.σ*w.k)*·) (p.t_eq h)
  unfold l at he ⊢
  linarith only [he,p.join h]
theorem small : p.tilt<1 := (le_mul_of_one_le_left (p.tpos h).le h.k.le).trans_lt (p.short h)
theorem beyond (hd : (hi w).δ<0) (hp : p.σ=1) : w.A*w.B<p.z := by
  have he := p.join h
  rw [hp,one_mul] at he
  have ha := mul_pos h.posA h.posB
  have ht := mul_neg_of_pos_of_neg ha hd
  rw [←poly_B,p.factor] at ht
  exact sub_neg.mp (neg_of_mul_neg_left ht (add_pos (mul_pos (sub_pos.mpr h.k) ha) he).le)
end Pole
end Chambers.Skies.Median