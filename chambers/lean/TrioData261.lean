import TrioStraddle261
import ChartTest261

/-! Normal form with an invariant horizontal source-to-sink
line and one off-axis source. -/
open Set
noncomputable section
namespace Chambers.Trio
open Chambers.Affine Chart Wheel
variable {p : Plane} {x y d t : ℝ}

structure Data where
  k : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  s : ℝ

namespace Data
variable (z : Data)
def Good := 0 < z.k ∧ 0 < z.a ∧ z.a < z.c ∧ z.s ≠ 0 ∧ z.b^2 < 4*(1-z.k)*z.c
def F (d : ℝ) : Coeff := rect (-z.a) d ((z.a+z.c)/z.s) z.k (z.b/z.s) (-z.c/z.s^2) 0
def mark : Plane := (0,z.s)
def side : Plane := (0,z.s*z.a/z.c)
def high := 1+(z.c-z.a)-z.b
theorem cont : Continuous z.F := by apply continuous_pi; intro i; fin_cases i <;> simp [F,rect] <;> fun_prop
theorem rect (d : ℝ) : Rect (z.F d) := by simp [F,Rect,Chart.rect]
theorem low (h : z.Good) : z.k < 1 := by
  have hc := h.2.1.trans h.2.2.1
  have hh := (sq_nonneg z.b).trans_lt h.2.2.2.2
  linarith only [pos_of_mul_pos_left hh hc.le]

theorem infty (h : z.Good) (d : ℝ) : ¬badInfinity (z.F d) ∧ angularTag (z.F d) = 1 := by
  have hn := h.2.2.2.1
  have hc := h.2.1.trans h.2.2.1
  have he : leadResultant (z.F d) = z.k*(-z.c/z.s^2) := by simp [leadResultant,Binary.resultant,F,Chart.rect]
  have hf : LeadingRegular (z.F d) := by
    apply (leading_polynomial _).2
    left; rw [he]; exact mul_ne_zero h.1.ne' (div_ne_zero (neg_ne_zero.mpr hc.ne') (pow_ne_zero _ hn))
  have hd : delta (z.F d) * z.s^2 = (1-z.k)^2*(z.b^2-4*(1-z.k)*z.c) := by
    simp [delta,Binary.delta,F,Chart.rect]; field_simp; ring
  have hh : delta (z.F d) < 0 :=
    neg_of_mul_neg_left (hd.symm ▸ mul_neg_of_pos_of_neg (sq_pos_of_pos (sub_pos.mpr (z.low h)))
      (sub_neg.mpr h.2.2.2.2)) (sq_nonneg _)
  exact ⟨infinity_regular hf hh.ne,ite_eq_right hh.not_gt⟩

theorem axis (h : z.Good) (hp : vel (z.F d) p = 0) (hy : p.2 = 0) :
    0 < det (z.F d) p ∧ 4*det (z.F d) p ≤ tr (z.F d) p^2 := by
  have he := congrArg Prod.fst hp
  simp [F,rect_vel,hy] at he
  simp [F,rect_det,rect_tr,hy]
  constructor
  · linarith only [he,h.2.1,mul_nonneg h.1.le (sq_nonneg p.1)]
  linarith only [sq_nonneg ((2*z.k-1)*p.1+d)]

theorem top (h : z.Good) (d : ℝ) :
    vel (z.F d) z.mark = 0 ∧ det (z.F d) z.mark = z.c-z.a ∧ tr (z.F d) z.mark = d+z.b := by
  have hs := h.2.2.2.1
  simp [F,mark,rect_vel,rect_det,rect_tr,Prod.ext_iff,hs]
  constructor
  · field_simp; ring
  ring

theorem corner (h : z.Good) (d : ℝ) :
    vel (z.F d) z.side = 0 ∧ det (z.F d) z.side < 0 := by
  have hs := h.2.2.2.1
  have hc := h.2.1.trans h.2.2.1
  constructor
  · simp [F,side,rect_vel,Prod.ext_iff]; field_simp; ring
  have he : z.c*det (z.F d) z.side = z.a*(z.a-z.c) := by
    simp [F,side,rect_det]; field_simp; ring
  exact neg_of_mul_neg_right (he.symm ▸ mul_neg_of_pos_of_neg h.2.1 (sub_neg.mpr h.2.2.1)) hc.le

theorem cover (h : z.Good) (hp : vel (z.F d) p = 0) : p.2 = 0 ∨ p = z.mark ∨ p = z.side := by
  by_cases hy : p.2 = 0
  · exact .inl hy
  have hs := h.2.2.2.1
  have hx : p.1 = 0 := by
    have ht := congrArg Prod.snd hp; simpa [F,rect_vel,hy] using ht
  have ht := congrArg Prod.fst hp
  simp [F,rect_vel,hx] at ht
  field_simp at ht
  have he : (p.2-z.s)*(z.c*p.2-z.s*z.a) = 0 := by linarith only [ht]
  right; rcases mul_eq_zero.mp he with he|he
  · exact .inl (Prod.ext hx (sub_eq_zero.mp he))
  exact .inr (Prod.ext hx ((eq_div_iff (h.2.1.trans h.2.2.1).ne').mpr (by linarith only [he])))

theorem finite (h : z.Good) (hd : 0 < d+z.b) : ¬badFinite (z.F d) := by
  rintro ⟨p,hp,ht⟩
  rcases z.cover h hp with hy|rfl|rfl
  · obtain ⟨hd,he⟩ := z.axis h hp hy
    rcases ht with he|⟨_,ht⟩
    · exact hd.ne' he
    rw [ht] at he; linarith
  · obtain ⟨_,hg,he⟩ := z.top h d
    rcases ht with ht|⟨_,ht⟩
    · linarith only [ht,hg,h.2.2.1]
    linarith only [ht,he,hd]
  rcases ht with ht|⟨ht,_⟩ <;> linarith only [ht,(z.corner h d).2]

theorem interior (h : z.Good) (hd : 0 < d+z.b) (N : Network (z.F d)) : N.Interior := by
  by_contra hn
  obtain ⟨u,v,a,b,hN⟩ := Network.antipodal (z.infty h _).1
    (fun p hp he => z.finite h hd ⟨p,hp,.inl he⟩) (z.infty h _).2 hn
  have hp : z.side ∈ zeros (z.F d) := (z.corner h d).1
  rw [hN.pair] at hp
  have ht : tr (z.F d) z.side^2 < 4*det (z.F d) z.side := by
    rcases hp with hp|hp
    · rw [hp]; exact hN.first
    rw [mem_singleton_iff.mp hp]; exact hN.second
  linarith only [ht,(z.corner h d).2,sq_nonneg (tr (z.F d) z.side)]

theorem nodal (h : z.Good) (he : z.high ≤ d) : z.F d ∈ U := by
  have hs : 0 < d+z.b := by unfold high at he; linarith only [he,h.2.2.1]
  have hn : Nonfocal (z.F d) := by
    intro p hp
    rcases z.cover h hp with hy|rfl|rfl
    · exact (z.axis h hp hy).2
    · obtain ⟨_,h1,h2⟩ := z.top h d
      rw [h1,h2]
      unfold high at he
      nlinarith only [he,hs,h.2.2.1,sq_nonneg (1-(z.c-z.a))]
    linarith only [(z.corner h d).2,sq_nonneg (tr (z.F d) z.side)]
  exact hn.regular (z.infty h d).1 (fun p hp hd => z.finite h hs ⟨p,hp,.inl hd⟩)

end Data
end Chambers.Trio
