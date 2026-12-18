import TripleSecant261
import HyperPath261

/-! Four ordered equilibrium abscissas, three negative and
one positive, in the quadratic transverse chart. -/
open Set
noncomputable section
namespace Chambers.FourRoots
open Chambers.Affine Chart Duet.Hyper
structure Row where
  k : ℝ
  a : ℝ
  x : ℝ
  u : ℝ
  y : ℝ
  v : ℝ

namespace Row
variable (w : Row)

def data : Data := ⟨w.k,w.x,w.y,w.a,-(w.u+w.v),w.u*w.v⟩
def base := w.data.make
def form (t : ℝ) := Tilt.move w.base t
def p := pt w.a w.x
def q := pt w.a w.y
def r := pt w.a w.v
def s := pt w.a w.u

structure Shape : Prop where
  high : 1 < w.k
  angle : w.a ≠ 0
  h₁ : w.x < w.u
  h₂ : w.u < w.y
  h₃ : w.y < 0
  h₄ : 0 < w.v

theorem factor (t : ℝ) : w.data.Q t = (t-w.u)*(t-w.v) := by unfold Data.Q data; ring

variable {w}
namespace Shape
variable (h : Shape w)
include h

theorem hx : w.x < 0 := h.h₁.trans (h.h₂.trans h.h₃)
theorem hu : w.u < 0 := h.h₂.trans h.h₃
theorem k : 0 < w.k := zero_lt_one.trans h.high
theorem setup : Data.Setup w.data := ⟨h.k,h.hx.ne,h.h₃.ne,(h.h₁.trans h.h₂).ne',h.angle⟩
theorem valid : Form w.base := by
  rw [base,Data.make,rect_form]
  exact .inr ⟨h.high,h.setup.c_sign.2.mpr (mul_neg_of_pos_of_neg
    (mul_pos_of_neg_of_neg h.hx h.h₃) (mul_neg_of_neg_of_pos h.hu h.h₄))⟩

theorem poly (t : ℝ) : quartic w.base t = w.k*(t-w.x)*(t-w.y)*((t-w.u)*(t-w.v)) := by
  rw [base,h.setup.poly,w.factor]; rfl

theorem roots : w.p ∈ zeros w.base ∧ w.q ∈ zeros w.base ∧ w.r ∈ zeros w.base ∧ w.s ∈ zeros w.base := by
  refine ⟨h.setup.roots.1,h.setup.roots.2,?_,?_⟩
  · exact (h.valid.1.root h.h₄.ne').mpr (by simp [h.poly])
  exact (h.valid.1.root h.hu.ne).mpr (by simp [h.poly])

theorem marks : w.p ∈ Chart.marks w.base ∧ w.q ∈ Chart.marks w.base ∧
    w.r ∈ Chart.marks w.base ∧ det w.base w.s < 0 := by
  have hp := h.setup.first
  have hq := h.setup.second
  rw [w.factor] at hp hq
  have hr := (h.setup.other h.roots.2.2.1
    (fun he => (h.hx.trans h.h₄).ne' (congrArg Prod.fst he))
    (fun he => (h.h₃.trans h.h₄).ne' (congrArg Prod.fst he))).2.2.2
  have hs := (h.setup.other h.roots.2.2.2
    (fun he => h.h₁.ne' (congrArg Prod.fst he))
    (fun he => h.h₂.ne (congrArg Prod.fst he))).2.2.2
  refine ⟨⟨h.roots.1,hp.mp ?_⟩,⟨h.roots.2.1,hq.mp ?_⟩,⟨h.roots.2.2.1,?_⟩,?_⟩
  · exact mul_pos (mul_pos_of_neg_of_neg h.hx (sub_neg.mpr (h.h₁.trans h.h₂)))
      (mul_pos_of_neg_of_neg (sub_neg.mpr h.h₁) (sub_neg.mpr (h.hx.trans h.h₄)))
  · exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos h.h₃ (sub_pos.mpr (h.h₁.trans h.h₂)))
      (mul_neg_of_pos_of_neg (sub_pos.mpr h.h₂) (sub_neg.mpr (h.h₃.trans h.h₄)))
  · change w.v*det w.base w.r=w.k*(w.v-w.x)*(w.v-w.y)*(2*w.v+ -(w.u+w.v)) at hr
    apply pos_of_mul_pos_right _ h.h₄.le
    rw [hr]
    exact mul_pos (mul_pos (mul_pos h.k (sub_pos.mpr (h.hx.trans h.h₄))) (sub_pos.mpr (h.h₃.trans h.h₄)))
      (by linarith only [h.hu,h.h₄])
  change w.u*det w.base w.s=w.k*(w.u-w.x)*(w.u-w.y)*(2*w.u+ -(w.u+w.v)) at hs
  apply neg_of_mul_pos_right _ h.hu.le
  rw [hs]
  exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos h.k (sub_pos.mpr h.h₁)) (sub_neg.mpr h.h₂))
    (by linarith only [h.hu,h.h₄])

theorem all {v : Plane} (hv : v ∈ zeros w.base) : v = w.p ∨ v = w.q ∨ v = w.r ∨ v = w.s := by
  obtain ⟨hn,he⟩ := h.valid.1.point hv h.angle
  have hp := (h.valid.1.root hn).mp (he ▸ hv)
  rw [h.poly] at hp
  simp only [mul_eq_zero,sub_eq_zero,h.k.ne',false_or] at hp
  rcases hp with (hp|hp)|hp|hp <;> rw [hp] at he
  · exact .inl he
  · exact .inr (.inl he)
  · exact .inr (.inr (.inr he))
  exact .inr (.inr (.inl he))

theorem positive {v : Plane} (hv : v ∈ zeros w.base) (hd : 0 ≤ det w.base v) : v = w.p ∨ v = w.q ∨ v = w.r :=
  (h.all hv).imp_right fun he => he.imp_right fun he => he.resolve_right fun ht => h.marks.2.2.2.not_ge (ht ▸ hd)

theorem simple : SimpleZeros w.base := by
  intro v hv
  rcases h.all hv with rfl|rfl|rfl|rfl
  · exact h.marks.1.2.ne'
  · exact h.marks.2.1.2.ne'
  · exact h.marks.2.2.1.2.ne'
  exact h.marks.2.2.2.ne

end Shape
end Row
end Chambers.FourRoots