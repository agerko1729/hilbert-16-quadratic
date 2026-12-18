import TrineUpper261

/-! The extreme marks in the node chart. The hypotheses here concern
the four roots and impose no inequalities on the shear. -/
open Set
noncomputable section
namespace Chambers.Trine.Data
open Chambers.Affine Chart Wheel
open FourRoots (Row)
variable (w : Data)

structure Roots : Prop where
  k : 1 < w.k
  hA : w.B < w.A
  hB : w.C < w.B
  hC : 0 < w.C
  v : 0 < w.v

def q := (w.row 1).q
def tilt₀ := w.k*w.A*w.v-(w.k-1)*w.B*w.C
def phase := w.m-w.tilt₀
def gate := w.d + w.A*(w.A-w.B) + w.k*(w.A-w.C)*(w.A+w.v)
def gate' := w.d + w.A*(w.A-w.C) + w.k*(w.A-w.B)*(w.A+w.v)
def shapeP := w.k*w.A*(w.A-w.B)*(w.A-w.C)*(w.A+w.v)
def shapeQ := w.k*w.C*(w.A-w.C)*(w.B-w.C)*(w.C+w.v)
def shapeR := w.k*w.v*(w.A+w.v)*(w.B+w.v)*(w.C+w.v)

variable {w}
namespace Roots
variable (h : w.Roots) {a : ℝ}
include h

theorem posB : 0 < w.B := h.hC.trans h.hB
theorem posA : 0 < w.A := h.posB.trans h.hA
theorem posK : 0 < w.k := zero_lt_one.trans h.k
theorem shape (ha : a ≠ 0) : (w.row a).Shape := ⟨h.k,ha,neg_lt_neg h.hA,neg_lt_neg h.hB,neg_neg_of_pos h.hC,h.v⟩
theorem one : (w.row 1).Shape := h.shape one_ne_zero
theorem form (ha : a ≠ 0) : Form (w.F a) := Tilt.form (h.shape ha).valid _
theorem chart : Form w.f := h.form one_ne_zero
theorem k_id : w.f 3 = w.k := by unfold f F; rw [h.one.rectangle]; rfl
theorem transverse (x : Plane) : (vel w.f x).2 = x.1*x.2+1 := by rw [h.chart.1.transverse,f,w.param]
theorem sense (x : Plane) : Network.sense w.f x = x.2 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h.chart.1
  simp [Network.sense,jac,h₁,h₃,h₄]

theorem trace (x : Plane) : tr w.f x = (2*w.k+1)*x.1+w.D+w.m*x.2 := by
  unfold f F;rw [h.one.rectangle]
  simp [tr,rect,row,D,Row.data,Duet.Hyper.Data.d]; ring

theorem T₁ (X : ℝ) : Gain.T w.f X = w.U₁ X := by
  unfold Gain.T f F;rw [h.one.rectangle]
  simp [rect,row,U₁,N,m,Row.data,Duet.Hyper.Data.d]; ring

theorem T₂ (X : ℝ) : Gain.T w.f (-X) = -w.U₂ X := by rw [h.T₁]; unfold U₁ U₂; ring

theorem R₁ (X : ℝ) : Gain.R w.f X = w.k*(X-w.A)*(X-w.B)*(X-w.C)*(X+w.v) := by
  unfold Gain.R f F;rw [h.one.rectangle]
  simp [rect,row,Row.data,Duet.Hyper.Data.d,Duet.Hyper.Data.c,Duet.Hyper.Data.e,Duet.Hyper.Data.j]
  ring

theorem R₂ (X : ℝ) : Gain.R w.f (-X) = w.k*(X-w.v)*(X+w.A)*(X+w.B)*(X+w.C) := by
  rw [h.R₁];ring

theorem alone {x : Plane} (hx : vel w.f x = 0) (hy : x.2 ≤ 0) : x=w.r := by
  rcases h.one.all ((Tilt.fixed _ _).subset hx) with rfl|rfl|rfl|rfl
  · exact ((div_pos_of_neg_of_neg (by norm_num [row]) (neg_neg_of_pos h.posA)).not_ge hy).elim
  · exact ((div_pos_of_neg_of_neg (by norm_num [row]) (neg_neg_of_pos h.hC)).not_ge hy).elim
  · rfl
  exact ((div_pos_of_neg_of_neg (by norm_num [row]) (neg_neg_of_pos h.posB)).not_ge hy).elim

theorem dp : w.A^2 * det w.f w.p = w.shapeP := by
  have he := h.one.dp
  have ht : det w.f w.p = det (w.row 1).base (w.row 1).p := Tilt.index _ _ _
  rw [ht]
  unfold Row.P row at he
  unfold shapeP row
  linarith only [he]

theorem dr : w.v^2 * det w.f w.r = w.shapeR := by
  have he := h.one.dr
  have ht : det w.f w.r = det (w.row 1).base (w.row 1).r := Tilt.index _ _ _
  rw [ht]
  unfold Row.R row at he
  unfold shapeR row
  linarith only [he]

theorem dq : w.C^2 * det w.f w.q = w.shapeQ := by
  have he := h.one.setup.dq
  rw [(w.row 1).factor] at he
  change -w.C*det (w.row 1).base (w.row 1).q=w.k*(-w.C- -w.A)*((-w.C- -w.B)*(-w.C-w.v)) at he
  have ht : det w.f w.q = det (w.row 1).base (w.row 1).q := Tilt.index _ _ _
  rw [ht]
  unfold shapeQ
  linear_combination -w.C*he

theorem tp : w.A * tr w.f w.p = w.d := by
  rw [h.trace,w.pole]
  unfold D m N
  field_simp [h.posA.ne']; ring

theorem tq : w.C * tr w.f w.q = w.U₁ w.C := by
  have he : w.q = (-w.C,1/w.C) := by simp [q,row,Row.q,pt]
  rw [h.trace,he]
  unfold D m U₁ N
  field_simp [h.hC.ne']; ring

theorem tv : w.v * tr w.f w.r = w.U₂ w.v := by
  rw [h.trace,w.mark]
  unfold D m U₂ N
  field_simp [h.v.ne']; ring

theorem focusP (ht : tr w.f w.p ^ 2 < 4*det w.f w.p) : w.d^2 < 4*w.shapeP := by
  rw [←h.tp,←h.dp,mul_pow]
  linarith only [mul_lt_mul_of_pos_left ht (sq_pos_of_pos h.posA)]

theorem open_gate (ht : tr w.f w.p ^ 2 < 4*det w.f w.p) : 0 < w.gate' ∧ 0 < w.gate := by
  have hu := h.focusP ht
  unfold shapeP at hu
  have ha := mul_pos h.posA (sub_pos.mpr (h.hB.trans h.hA))
  have hb := mul_pos (mul_pos h.posK (sub_pos.mpr h.hA)) (add_pos h.posA h.v)
  have hi : w.d^2 < (w.A*(w.A-w.C)+w.k*(w.A-w.B)*(w.A+w.v))^2 := by
    linarith only [hu,sq_nonneg (w.A*(w.A-w.C)-w.k*(w.A-w.B)*(w.A+w.v))]
  have hp : 0 < w.gate' := by
    unfold gate'
    by_contra! hn
    have ht : w.A*(w.A-w.C)+w.k*(w.A-w.B)*(w.A+w.v) ≤ -w.d := by linarith only [hn]
    linarith only [hi,pow_le_pow_left₀ (add_pos ha hb).le ht 2]
  refine ⟨hp,hp.trans ?_⟩
  unfold gate gate'
  linarith only [mul_pos (sub_pos.mpr h.hB)
    (add_pos (mul_pos (sub_pos.mpr h.k) h.posA) (mul_pos h.posK h.v))]

theorem inner (ht : 0 < w.gate') : 0 < tr w.f w.q ∧ 4*det w.f w.q < tr w.f w.q^2 := by
  let a := w.C*(w.A-w.C)
  let b := w.k*(w.B-w.C)*(w.C+w.v)
  have ha : 0 < a := mul_pos h.hC (sub_pos.mpr (h.hB.trans h.hA))
  have hb : 0 < b := mul_pos (mul_pos h.posK (sub_pos.mpr h.hB)) (add_pos h.hC h.v)
  have he : w.C*tr w.f w.q = w.gate' + a+b := by
    rw [h.tq]
    unfold U₁ N gate' a b; ring
  refine ⟨pos_of_mul_pos_right (he.symm ▸ add_pos (add_pos ht ha) hb) h.hC.le,?_⟩
  apply lt_of_mul_lt_mul_left (a:=w.C^2) _ (sq_nonneg _)
  have hu : w.C^2*det w.f w.q=a*b := by rw [h.dq]; unfold shapeQ a b; ring
  have hx : a+b < w.C*tr w.f w.q := by linarith only [he,ht]
  linarith only [hu,sq_nonneg (a-b),pow_lt_pow_left₀ hx (add_pos ha hb).le (by norm_num : 2 ≠ 0)]

theorem after_gate (ht : 0 ≤ w.phase) : 0 < w.gate' := by
  unfold phase tilt₀ m N at ht
  unfold gate'
  linarith only [ht,mul_pos (sub_pos.mpr h.hA)
    (add_pos (mul_pos (sub_pos.mpr h.k) h.hC) (mul_pos h.posK h.v))]

end Roots
end Chambers.Trine.Data
