import OppTransform261
import FenceBounds261
open Set
noncomputable section
namespace Chambers.Opposite
open Chambers.Affine
open Chambers.Offset (form Raw)
open FourCycles (DoubleParams)
variable {p : DoubleParams} {y : ℝ}

def g (p : DoubleParams) := -(p.K/(1+2*p.q))
def b (p : DoubleParams) := p.e + p.C*p.K
def d (p : DoubleParams) := p.j - g p + p.K*b p
def e (p : DoubleParams) := (1+p.K)*g p + p.K*d p
def cubic (p : DoubleParams) (y : ℝ) := p.C*y^3+b p*y^2+d p*y+e p

structure Test (p : DoubleParams) : Prop where
  shape : Shape p
  frac : Fraction.Shape (other p)
  C : p.C<0
  gpos : 0 < g p
  h₁ : 0 < p.C+b p
  h₂ : d p ^ 2 < 4*(p.C+b p)*e p
  h₃ : 3*p.C+2*b p < 0
  h₄ : d p < 0
  upper : cubic p (11/10)<0

namespace Test
variable (h : Test p)
include h

theorem left (hy : y ≤ 1) : 0 < cubic p y := by
  have ht : 0 < (p.C+b p)*y^2+d p*y+e p := by
    apply pos_of_mul_pos_right _ (show 0 ≤ 4*(p.C+b p) by linarith [h.h₁])
    nlinarith only [h.h₂,sq_nonneg (2*(p.C+b p)*y+d p)]
  have hu := mul_nonneg (mul_nonneg_of_nonpos_of_nonpos h.C.le (sub_nonpos.mpr hy)) (sq_nonneg y)
  unfold cubic; linarith only [hu,ht]

theorem decreasing : StrictAntiOn (cubic p) (Ici 1) := by
  have hd (t : ℝ) : HasDerivAt (cubic p) (t*(3*p.C*t+2*b p)+d p) t := by
    have ht := hasDerivAt_id' t
    apply (((((ht.pow 3).const_mul p.C).add ((ht.pow 2).const_mul (b p))).add
      (ht.const_mul (d p))).add_const (e p)).congr_deriv
    simp; ring
  apply strictAntiOn_of_deriv_neg (convex_Ici _) (fun t _ => (hd t).continuousAt.continuousWithinAt)
  rw [interior_Ici]
  intro t ht
  rw [(hd t).deriv]
  apply add_neg _ h.h₄
  apply mul_neg_of_pos_of_neg (zero_lt_one.trans ht)
  linarith only [h.h₃,mul_lt_mul_of_neg_left ht h.C]

theorem root : ∃ y : ℝ, 1 < y ∧ y < 11/10 ∧ cubic p y = 0 := by
  have hc : Continuous (cubic p) := by unfold cubic; fun_prop
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc' (by norm_num : (1:ℝ) ≤ 11/10)
    hc.continuousOn ⟨h.upper.le,(h.left le_rfl).le⟩
  exact ⟨y,lt_of_not_ge (fun hx => (h.left hx).ne' he),
    lt_of_le_of_ne hy.2 (fun hz => h.upper.ne (hz ▸ he)),he⟩

theorem vanish : p.R p.K = 0 := by
  have hh := h.shape.zero
  unfold DoubleParams.V at hh
  rcases div_eq_zero_iff.mp hh with hh|hh
  · exact neg_eq_zero.mp hh
  linarith [h.shape.opp.1]

theorem poly (hy : y ≠ 0) :
    y^2*p.R y = p.C*y^4+p.e*y^3+(p.j-g p)*y^2+(1+p.K)*g p*y+p.q*(g p)^2 := by
  have hg : p.chart.g = -g p := by simp [g,DoubleParams.chart]
  rw [p.R_eq hy,hg]
  field_simp; ring

theorem factor (hy : y ≠ 0) : y^2*p.R y = (y-p.K)*cubic p y := by
  have ha := h.poly h.shape.opp.1.ne
  rw [h.vanish,mul_zero] at ha
  rw [h.poly hy]
  unfold cubic e d b
  linear_combination -ha

theorem only {x : ℝ} (hx : 1 < x) (h₁ : cubic p x=0) (hy : y ≠ 0) (hz : p.R y = 0) :
    y = p.K ∨ y = x := by
  have ha := h.factor hy
  rw [hz,mul_zero] at ha
  rcases mul_eq_zero.mp ha.symm with hu|hu
  · exact .inl (sub_eq_zero.mp hu)
  have hl : 1 ≤ y := le_of_not_gt fun hh => (h.left hh.le).ne' hu
  exact .inr (h.decreasing.injOn hl hx.le (hu.trans h₁.symm))

end Test

def mark (p : DoubleParams) (y : ℝ) : Plane := (g p/y,y)
def side (p : DoubleParams) (y : ℝ) : Plane := (-g p/y,y)

theorem value (p : DoubleParams) {y : ℝ} (hy : y ≠ 0) :
    vel (form p) (mark p y) = (p.R y,0) := by
  rw [p.R_eq hy]
  ext <;> simp [vel,hom,form,mark,g,DoubleParams.chart] <;> field_simp <;> ring

theorem side_vel (p : DoubleParams) (x y : ℝ) :
    vel (cage p).p.make (-x,y) = ((vel (form p) (x,y)).1,-(vel (form p) (x,y)).2) := by
  ext <;> simp [vel,hom,cage,form,Raw.make] <;> ring

theorem side_det (p : DoubleParams) (x y : ℝ) :
    det (cage p).p.make (-x,y) = det (form p) (x,y) := by
  simp [det,cage,form,Raw.make]; ring

theorem side_trace (p : DoubleParams) (x y : ℝ) :
    tr (cage p).p.make (-x,y) = -tr (form p) (x,y) := by
  simp [tr,cage,form,Raw.make]; ring

end Chambers.Opposite
