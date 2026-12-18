import RootsRise261
import ReciprocalQuartic261

/-! Rectangular chart with three sources. The transverse
constant is scaled to one. The positive root need not be one. -/
open Set
noncomputable section
namespace Chambers.Trine
open Chambers.Affine Chart Wheel
open FourRoots (Row)

structure Data where
  k : ℝ
  A : ℝ
  B : ℝ
  C : ℝ
  v : ℝ
  d : ℝ

namespace Data
variable (w : Data)

def row (a : ℝ) : Row := ⟨w.k,a,-w.A,-w.B,-w.C,w.v⟩
def N := (w.k+1)*w.A+w.k*(w.v-w.B-w.C)
def m := w.A*w.N+w.d
def F (a : ℝ) := (w.row a).form (w.m/a)
def f := w.F 1
def p := (w.row 1).p
def r := (w.row 1).r
def s := (w.row 1).s
def D := w.k*(w.A+w.B+w.C-w.v)
def U₁ (X : ℝ) := (w.A-X)*((2*w.k+1)*X+w.N)+w.d
def U₂ (X : ℝ) := (X+w.A)*((2*w.k+1)*X-w.N)-w.d

structure Good : Prop where
  k : 1 < w.k
  hA : w.B < w.A
  hB : w.C < w.B
  hC : 0 < w.C
  v : 0 < w.v
  d : 0 < w.d
  last : 0 < w.U₂ w.v

theorem pole : w.p = (-w.A,1/w.A) := by simp [p,row,Row.p,pt]
theorem mark : w.r = (w.v,-1/w.v) := rfl
theorem seat : w.s = (-w.B,1/w.B) := by simp [s,row,Row.s,pt]

theorem param (a : ℝ) : w.F a 6 = a := by
  unfold F Row.form Row.base;rw [Tilt.spec (w.row a).data.rectangular]; rfl

variable {w}
namespace Good
variable (h : w.Good) {a : ℝ}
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

theorem allUp (ha : a ≠ 0) : (w.row a).allUp (w.m/a) := by
  have hx := (h.shape ha).rate (neg_ne_zero.mpr h.posA.ne') (w.m/a)
  have hv := (h.shape ha).rate h.v.ne' (w.m/a)
  change -w.A*tr (w.F a) (w.row a).p = _ at hx
  change w.v*tr (w.F a) (w.row a).r = _ at hv
  have he : w.A*tr (w.F a) (w.row a).p = w.d := by
    simp only [Row.T,row,div_mul_cancel₀ _ ha,m,N] at hx ⊢
    linarith only [hx]
  have hu : w.v*tr (w.F a) (w.row a).r = w.U₂ w.v := by
    simp only [Row.T,row,div_mul_cancel₀ _ ha,m,N,U₂] at hv ⊢
    linarith only [hv]
  exact ⟨pos_of_mul_pos_right (he.symm ▸ h.d) h.posA.le,
    pos_of_mul_pos_right (hu.symm ▸ h.last) h.v.le⟩

theorem finite : ¬badFinite w.f := by
  have hu := h.allUp (a:=1) one_ne_zero
  rintro ⟨p,hp,hd|⟨hd,ht⟩⟩
  · exact h.one.simple_form _ p hp hd
  unfold f F Row.form at hd
  rw [Tilt.index] at hd
  rcases h.one.positive ((Tilt.fixed _ _).subset hp) hd.le with rfl|rfl|rfl
  · exact hu.1.ne' ht
  · exact (h.one.inner hu.1).1.ne' ht
  exact hu.2.ne' ht

theorem focus {x : Plane} (hx : vel w.f x = 0) (ht : tr w.f x^2 < 4*det w.f x) : x=w.p ∨ x=w.r := by
  have he : det w.f x = det (w.row 1).base x := Tilt.index _ _ _
  rw [he] at ht
  have hd : 0 ≤ det (w.row 1).base x := by linarith only [ht,sq_nonneg (tr w.f x)]
  rcases h.one.positive ((Tilt.fixed _ _).subset hx) hd with rfl|rfl|rfl
  · exact .inl rfl
  · exact (ht.not_ge (h.one.inner (h.allUp one_ne_zero).1).2).elim
  exact .inr rfl

theorem alone {x : Plane} (hx : vel w.f x = 0) (hy : x.2 ≤ 0) : x=w.r := by
  rcases h.one.all ((Tilt.fixed _ _).subset hx) with rfl|rfl|rfl|rfl
  · exact ((div_pos_of_neg_of_neg (by norm_num [row]) (neg_neg_of_pos h.posA)).not_ge hy).elim
  · exact ((div_pos_of_neg_of_neg (by norm_num [row]) (neg_neg_of_pos h.hC)).not_ge hy).elim
  · rfl
  exact ((div_pos_of_neg_of_neg (by norm_num [row]) (neg_neg_of_pos h.posB)).not_ge hy).elim

end Good
end Data
end Chambers.Trine