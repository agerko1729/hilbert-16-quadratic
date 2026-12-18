import RootsThree261

/-! A common nodal shear when the left two marks are sources
and the right mark is a sink. -/
open Set
noncomputable section
namespace Chambers.FourRoots.Row
open Chambers.Affine Chart
variable (w : Row)

def total := Tilt.need w.base w.p+Tilt.need w.base w.q+Tilt.need w.base w.r
def shear := (w.v-w.x)*w.total/w.a
def chosen := w.form w.shear
def Positive (t : ℝ) := 0 < tr (w.form t) w.p ∧ 0 < tr (w.form t) w.q ∧ tr (w.form t) w.r < 0

theorem need (v : Plane) (hv : v=w.p ∨ v=w.q ∨ v=w.r) : Tilt.need w.base v < w.total := by
  rcases hv with rfl|rfl|rfl <;> unfold total <;>
    linarith only [Tilt.need_pos w.base w.p,Tilt.need_pos w.base w.q,Tilt.need_pos w.base w.r]

variable {w}
namespace Shape
variable (h : w.Shape)
include h

theorem reach (v : Plane) (hv : v=w.p ∨ v=w.q ∨ v=w.r) :
    v.1*w.shear*v.2 = -(w.v-w.x)*w.total := by
  have he := h.valid.1.xy (show v ∈ zeros w.base by
    rcases hv with rfl|rfl|rfl
    · exact h.roots.1
    · exact h.roots.2.1
    exact h.roots.2.2.1)
  have he' : v.1*v.2 = -w.a := he
  rw [show v.1*w.shear*v.2=w.shear*(v.1*v.2) by ring,he',shear]
  field_simp [h.angle]

theorem up_node (v : Plane) (hv : v=w.p ∨ v=w.q) : Tilt.Large w.base v (tr w.chosen v) := by
  have hd : 0 < det w.base v := by rcases hv with rfl|rfl; exact h.marks.1.2; exact h.marks.2.1.2
  have hx : v.1 < 0 := by rcases hv with rfl|rfl; exact h.hx; exact h.h₃
  have hz : w.x ≤ v.1 := by rcases hv with rfl|rfl; exact le_rfl; exact (h.h₁.trans h.h₂).le
  have hc : v=w.p ∨ v=w.q ∨ v=w.r := hv.imp_right Or.inl
  have he := h.reach v hc
  have hn := w.need v hc
  have hh : w.total < w.shear*v.2 := by
    apply lt_of_mul_lt_mul_left _ (neg_nonneg.mpr hx.le)
    linarith only [he,mul_lt_mul_of_pos_right (show -v.1 < w.v-w.x by linarith only [hz,h.h₄])
      ((Tilt.need_pos _ _).trans hn)]
  apply Tilt.big hd
  rw [chosen,form,Tilt.rate h.valid.1]
  linarith only [hn,hh,neg_abs_le (tr w.base v)]

theorem down_node : Tilt.Large w.base w.r (-tr w.chosen w.r) := by
  have hn := w.need _ (.inr (.inr rfl))
  have he := h.reach _ (.inr (.inr rfl))
  change w.v*w.shear*w.r.2 = _ at he
  have hh : w.total < -(w.shear*w.r.2) := by
    apply lt_of_mul_lt_mul_left _ h.h₄.le
    linarith only [he,mul_neg_of_neg_of_pos h.hx ((Tilt.need_pos _ _).trans hn)]
  apply Tilt.big h.marks.2.2.1.2
  rw [chosen,form,Tilt.rate h.valid.1]
  linarith only [hn,hh,le_abs_self (tr w.base w.r)]

theorem signs : w.Positive w.shear :=
  ⟨(h.up_node _ (.inl rfl)).1,(h.up_node _ (.inr rfl)).1,neg_pos.mp h.down_node.1⟩

theorem nodes : Nonfocal w.chosen := by
  intro v hv
  have he : det w.chosen v = det w.base v := Tilt.index _ _ _
  rw [he]
  rcases h.all ((Tilt.fixed _ _).subset hv) with rfl|rfl|rfl|rfl
  · exact (h.up_node _ (.inl rfl)).2
  · exact (h.up_node _ (.inr rfl)).2
  · simpa only [neg_sq] using h.down_node.2
  exact (mul_neg_of_pos_of_neg (by norm_num) h.marks.2.2.2).le.trans (sq_nonneg _)

theorem regular : w.chosen ∈ U := by
  apply h.nodes.regular (Tilt.form h.valid w.shear).infty.1
  intro v hv
  rw [chosen,form,Tilt.index]
  exact h.simple _ ((Tilt.fixed _ _).subset hv)

theorem joined (t : ℝ) (hf : w.form t ∈ U) (ho : Wheel.NoOrbit (w.form t))
    (hp : w.Positive t) : JoinedIn U (w.form t) w.chosen := by
  have he : Tilt.move (w.form t) (w.shear-t) = w.chosen := by
    rw [form,Duet.Hyper.tilt_add h.valid.1,add_sub_cancel]; rfl
  rw [←he]
  refine Tilt.targeted hf ho (Tilt.form h.valid _) ?_
  intro v hv
  have ht : v ∈ zeros w.base := (Tilt.fixed _ _).subset hv.1
  have hd : det (w.form t) v = det w.base v := Tilt.index _ _ _
  have hd' : det w.chosen v = det w.base v := Tilt.index _ _ _
  refine ⟨1,le_rfl,?_⟩
  rw [one_mul,he,hd,←hd']
  refine ⟨?_,h.nodes _ ((Tilt.fixed _ _).symm.subset ht)⟩
  rcases h.positive ht (hd ▸ hv.2.le) with rfl|rfl|rfl
  · exact mul_pos hp.1 h.signs.1
  · exact mul_pos hp.2.1 h.signs.2.1
  exact mul_pos_of_neg_of_neg hp.2.2 h.signs.2.2

end Shape
end Chambers.FourRoots.Row