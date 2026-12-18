import BendFamily261

/-! A convex parameter domain for the weak-focus slice.
    The height is the excess of the second damping root over one.
    The remaining parameters are the inverse index minus one,
    the ratio of the two excesses and the fractional smaller root. -/
open Set
noncomputable section
namespace Chambers.Flank
open Chambers.Affine
structure Slopes where
  j : ℝ
  u : ℝ
  e : ℝ

namespace Slopes
variable (w : Slopes) (g x : ℝ)
def k := w.u+w.j-1
def p := 1/(1+w.j)
def S := 2*w.j+w.k*x
def a := 1+w.u*x
def b := w.e*w.S x
def c := (1-w.e)*w.S x
def F : Well := ⟨w.p,w.a x,w.b x,w.c x,g⟩
def cost := 1+w.p-1/(1+w.b x)-1/(1+w.c x)
def radius := w.a x*(w.S x)^2/(1+x)^2
def coef := 4*(1+w.p)*w.p*w.e*(1-w.e)
def A := (1-2*w.p)*g
structure Sector : Prop where
  unit : |g|=1
  j : -1<w.j
  sign : 0<(w.j-1)*g
  u : 1<w.u
  k : 0<w.k
  left : 0<w.e
  right : w.e<1/2

structure Clear : Prop where
  pos : 0<x
  sum : 0<w.S x
  delta : (w.A g)^2<w.coef*w.radius x
  sign : 1-1/w.u<x*w.cost x

variable {w g x}
namespace Sector
variable (h : w.Sector g)
include h
theorem index : 0<w.p := one_div_pos.mpr (by linarith only [h.j])
theorem inv_id : w.p*(1+w.j)=1 := div_mul_cancel₀ _ (by linarith only [h.j])
theorem amp : 0<w.A g := by
  have he : w.A g=w.p*((w.j-1)*g) := by unfold A;linear_combination -g*h.inv_id
  rw [he];exact mul_pos h.index h.sign
theorem coef : 0<w.coef := by
  have ha := h.index
  have he := h.left
  have hf : 0<1-w.e := by linarith only [h.right]
  unfold Slopes.coef;positivity
theorem T (x : ℝ) : (w.F g x).T=w.A g*(2+x) := by
  unfold Well.T F a b c S Slopes.k A
  dsimp only
  linear_combination g*(2+x)*h.inv_id
theorem seed (x : ℝ) : (w.F g x).seed= -w.A g*(1+x) := by
  rw [Well.seed,h.T,show (w.F g x).A=w.A g from rfl];ring
theorem good (hx : 0<x) (hs : 0<w.S x) : (w.F g x).Base := by
  refine ⟨h.index,h.unit,h.amp,?_,mul_pos h.left hs,mul_lt_mul_of_pos_right (by linarith only [h.right]) hs⟩
  exact lt_add_of_pos_right 1 (mul_pos (zero_lt_one.trans h.u) hx)
theorem pole (hx : 0<x) : tr ((w.F g x).F (w.F g x).seed) ((w.F g x).pole (w.a x))<0 := by
  have ha : 1+x<w.a x := by unfold a;nlinarith only [mul_pos (sub_pos.mpr h.u) hx]
  have hb : 1<w.a x := by linarith only [ha,hx]
  have hc := zero_lt_one.trans hb
  rw [Well.trace_at _ h.unit,h.T,h.seed]
  change w.A g*(2+x)+(-w.A g*(1+x))/w.a x-w.A g*w.a x<0
  apply neg_of_mul_neg_left _ hc.le
  rw [show (w.A g*(2+x)+(-w.A g*(1+x))/w.a x-w.A g*w.a x)*w.a x =
      -w.A g*(w.a x-1)*(w.a x-(1+x)) by field_simp;ring]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos h.amp) (sub_pos.mpr hb)) (sub_pos.mpr ha)
theorem merit (hx : 0<x) : (w.F g x).score=w.A g*(x*w.cost x-(1-1/w.u)) := by
  have hu := (zero_lt_one.trans h.u).ne'
  have he : (w.F g x).testScore=w.cost x+1/(w.u*x) := by
    unfold Well.testScore F a cost;dsimp;ring
  rw [Well.score,h.T,he,show (w.F g x).A=w.A g from rfl]
  field_simp;ring
theorem gap (hx : 0<x) : (w.A g)^2<w.coef*w.radius x ↔ (w.F g x).seed^2<(w.F g x).width := by
  have he : w.coef*w.radius x=(w.F g x).width/(1+x)^2 := by
    unfold Slopes.coef radius Well.width F b c; dsimp;ring
  rw [he,lt_div_iff₀ (sq_pos_of_pos (add_pos zero_lt_one hx)),h.seed,mul_pow,neg_sq]
theorem prime (hx : w.Clear g x) : (w.F g x).Prime := by
  refine ⟨h.good hx.pos hx.sum,(h.gap hx.pos).mp hx.delta,?_,h.pole hx.pos,?_⟩
  · rw [h.seed];exact mul_neg_of_neg_of_pos (neg_neg_of_pos h.amp) (add_pos zero_lt_one hx.pos)
  rw [h.merit hx.pos]
  exact mul_pos h.amp (sub_pos.mpr hx.sign)
end Sector
end Slopes
end Chambers.Flank