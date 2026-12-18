import RootsOrder261
import RootsNode261

/-! Nodal shear bounds at the two extreme marks.
The middle mark is a strict node as soon as the leftmost is a source. -/
open Set
noncomputable section
namespace Chambers.FourRoots.Row
open Chambers.Affine Chart Duet.Hyper
variable (w : Row)

def allUp (t : ℝ) := 0 < tr (w.form t) w.p ∧ 0 < tr (w.form t) w.r
def T (s : ℝ) := s*((2*w.k+1)*s-w.k*(w.x+w.u+w.y+w.v))
def P := w.x*(w.x-w.u)*(w.x-w.y)*(w.x-w.v)
def R := w.v*(w.v-w.x)*(w.v-w.u)*(w.v-w.y)
def left := w.T w.x+2*Real.sqrt w.k*Real.sqrt w.P
def right := w.T w.v-2*Real.sqrt w.k*Real.sqrt w.R
def nodal := w.form (w.left/w.a)
def feasible := w.left ≤ w.right

variable {w}
namespace Shape
variable (h : w.Shape) {t s : ℝ}
include h

theorem rectangle (t : ℝ) : w.form t = rect (w.data.j+t*w.a) w.data.d w.data.e w.k t w.data.c w.a := by
  rw [form,Tilt.spec h.valid.1,base]; simp [Data.make,rect,data]

theorem rate (hs : s ≠ 0) (t : ℝ) : s*tr (w.form t) (pt w.a s) = w.T s-t*w.a := by
  rw [h.rectangle]
  simp [tr,rect,pt,Data.d,data,T]; field_simp; ring

theorem dp : w.x^2*det w.base w.p = w.k*w.P := by
  have he := h.setup.dp
  rw [w.factor] at he
  change w.x*det w.base w.p=w.k*(w.x-w.y)*((w.x-w.u)*(w.x-w.v)) at he
  unfold P; linear_combination w.x*he

theorem dr : w.v^2*det w.base w.r = w.k*w.R := by
  have he := (h.setup.other h.roots.2.2.1
    (fun he => (h.hx.trans h.h₄).ne' (congrArg Prod.fst he))
    (fun he => (h.h₃.trans h.h₄).ne' (congrArg Prod.fst he))).2.2.2
  change w.v*det w.base w.r=w.k*(w.v-w.x)*(w.v-w.y)*(2*w.v+ -(w.u+w.v)) at he
  unfold R; linear_combination w.v*he

theorem posP : 0 < w.P := pos_of_mul_pos_right
  (h.dp ▸ mul_pos (sq_pos_of_ne_zero h.hx.ne) h.marks.1.2) h.k.le

theorem posR : 0 < w.R := pos_of_mul_pos_right
  (h.dr ▸ mul_pos (sq_pos_of_pos h.h₄) h.marks.2.2.1.2) h.k.le

theorem inner (hp : 0 < tr (w.form t) w.p) : Tilt.Large w.base w.q (tr (w.form t) w.q) := by
  have hu := Tilt.Secant.make h.valid h.angle h.marks.2.1 h.marks.1
    (fun he => (h.h₁.trans h.h₂).ne (congrArg Prod.fst he))
  obtain ⟨hq,hp'⟩ := hu.forward (h.h₁.trans h.h₂)
  let m := Tilt.short w.base w.q w.p
  have hx : w.x*tr (w.form t) w.p < w.x*tr (w.form m) w.p :=
    mul_lt_mul_of_neg_left ((neg_pos.mp hp'.1).trans hp) h.hx
  unfold p at hx
  rw [h.rate h.hx.ne,h.rate h.hx.ne] at hx
  have hy : w.y*tr (w.form t) w.q < w.y*tr (w.form m) w.q := by
    unfold q; rw [h.rate h.h₃.ne,h.rate h.h₃.ne]
    linarith only [hx]
  have ht := (mul_lt_mul_left_of_neg h.h₃).mp hy
  exact ⟨hq.1.trans ht,hq.2.trans (pow_le_pow_left₀ hq.1.le ht.le 2)⟩

private theorem large {a b c d : ℝ} (hd : 0 < d) (ha : 0 < a) (he : a^2*b=w.k*d) :
    (0 < c ∧ 4*b ≤ c^2) ↔ 2*Real.sqrt w.k*Real.sqrt d ≤ a*c := by
  have hz : (2*Real.sqrt w.k*Real.sqrt d)^2 = a^2*(4*b) := by
    rw [mul_pow,mul_pow,Real.sq_sqrt h.k.le,Real.sq_sqrt hd.le]
    linarith only [he]
  have hu : 0 < 2*Real.sqrt w.k*Real.sqrt d :=
    mul_pos (mul_pos two_pos (Real.sqrt_pos.mpr h.k)) (Real.sqrt_pos.mpr hd)
  constructor
  · rintro ⟨hc,hh⟩
    rw [←sq_le_sq₀ hu.le (mul_pos ha hc).le,hz,mul_pow]
    exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)
  intro hh
  have hc := hu.trans_le hh
  refine ⟨pos_of_mul_pos_right hc ha.le,?_⟩
  rw [←sq_le_sq₀ hu.le hc.le,hz,mul_pow] at hh
  exact le_of_mul_le_mul_left hh (sq_pos_of_pos ha)

theorem lower : Tilt.Large w.base w.p (tr (w.form t) w.p) ↔ w.left ≤ t*w.a := by
  rw [Tilt.Large,h.large h.posP (neg_pos.mpr h.hx) (by rw [neg_sq,h.dp]),neg_mul]
  unfold p left
  rw [h.rate h.hx.ne]
  constructor <;> intro he <;> linarith

theorem upper : Tilt.Large w.base w.r (tr (w.form t) w.r) ↔ t*w.a ≤ w.right := by
  rw [Tilt.Large,h.large h.posR h.h₄ h.dr]
  unfold r right
  rw [h.rate h.h₄.ne']
  constructor <;> intro he <;> linarith

theorem cover : (w.allUp t ∧ Nonfocal (w.form t)) ↔ t*w.a ∈ Icc w.left w.right := by
  have he (v : Plane) : det (w.form t) v = det w.base v := Tilt.index _ _ _
  rw [mem_Icc,← h.lower,← h.upper]
  constructor
  · rintro ⟨⟨hp,hr⟩,hm⟩
    refine ⟨⟨hp,?_⟩,⟨hr,?_⟩⟩ <;> rw [←he]
    · exact hm _ ((Tilt.fixed _ _).symm.subset h.roots.1)
    exact hm _ ((Tilt.fixed _ _).symm.subset h.roots.2.2.1)
  rintro ⟨hp,hr⟩
  refine ⟨⟨hp.1,hr.1⟩,?_⟩
  intro v hv
  rw [he]
  rcases h.all ((Tilt.fixed _ _).subset hv) with rfl|rfl|rfl|rfl
  · exact hp.2
  · exact (h.inner hp.1).2
  · exact hr.2
  exact (mul_neg_of_pos_of_neg (by norm_num) h.marks.2.2.2).le.trans (sq_nonneg _)

theorem simple_form (t : ℝ) : SimpleZeros (w.form t) := by
  intro p hp
  rw [form,Tilt.index]
  exact h.simple _ ((Tilt.fixed _ _).subset hp)

theorem low (hs : w.feasible) : w.allUp (w.left/w.a) ∧ Nonfocal w.nodal :=
  h.cover.mpr (by rw [div_mul_cancel₀ _ h.angle]; exact ⟨le_rfl,hs⟩)

theorem low_regular (hs : w.feasible) : w.nodal ∈ U :=
  (h.low hs).2.regular (Tilt.form h.valid _).infty.1 (h.simple_form _)

theorem toLow (hs : w.feasible) (hf : w.form t ∈ U) (ho : Wheel.NoOrbit (w.form t))
    (hv : w.allUp t) : JoinedIn U (w.form t) w.nodal := by
  obtain ⟨hw,hn⟩ := h.low hs
  have he : Tilt.move (w.form t) (w.left/w.a-t) = w.nodal := by
    rw [form,Duet.Hyper.tilt_add h.valid.1,add_sub_cancel]; rfl
  rw [←he]
  refine Tilt.targeted hf ho (Tilt.form h.valid _) ?_
  intro v hv'
  have ht : v ∈ zeros w.base := (Tilt.fixed _ _).subset hv'.1
  have hd : det (w.form t) v = det w.base v := Tilt.index _ _ _
  have hd' : det w.nodal v = det w.base v := Tilt.index _ _ _
  refine ⟨1,le_rfl,?_⟩
  rw [one_mul,he,hd,←hd']
  refine ⟨?_,hn _ ((Tilt.fixed _ _).symm.subset ht)⟩
  rcases h.positive ht (hd ▸ hv'.2.le) with rfl|rfl|rfl
  · exact mul_pos hv.1 hw.1
  · exact mul_pos (h.inner hv.1).1 (h.inner hw.1).1
  exact mul_pos hv.2 hw.2

end Shape
end Chambers.FourRoots.Row