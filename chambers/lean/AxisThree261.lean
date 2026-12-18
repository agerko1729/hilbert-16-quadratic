import TrioFrame261
import ChartTest261

/-! Normal form with an invariant horizontal source-to-sink
line and one off-axis source. -/
open Set
noncomputable section
namespace Chambers.AxisThree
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
def Good := 0 < z.k ∧ 0 < z.a ∧ z.a < z.c ∧ z.s ≠ 0 ∧ z.k ≠ 1 ∧ 4*(1-z.k)*z.c < z.b^2
def F (d : ℝ) : Coeff := rect (-z.a) d ((z.a+z.c)/z.s) z.k (z.b/z.s) (-z.c/z.s^2) 0
def mark : Plane := (0,z.s)
def side : Plane := (0,z.s*z.a/z.c)
def high := 1+(z.c-z.a)-z.b
theorem cont : Continuous z.F := by apply continuous_pi; intro i; fin_cases i <;> simp [F,rect] <;> fun_prop
theorem rect (d : ℝ) : Rect (z.F d) := by simp [F,Rect,Chart.rect]
theorem infty (h : z.Good) (d : ℝ) : ¬badInfinity (z.F d) ∧ angularTag (z.F d) = 3 := by
  have hn := h.2.2.2.1
  have hc := h.2.1.trans h.2.2.1
  have he : leadResultant (z.F d) = z.k*(-z.c/z.s^2) := by simp [leadResultant,Binary.resultant,F,Chart.rect]
  have hf : LeadingRegular (z.F d) := by
    apply (leading_polynomial _).2
    left; rw [he]; exact mul_ne_zero h.1.ne' (div_ne_zero (neg_ne_zero.mpr hc.ne') (pow_ne_zero _ hn))
  have hd : delta (z.F d) * z.s^2 = (1-z.k)^2*(z.b^2-4*(1-z.k)*z.c) := by
    simp [delta,Binary.delta,F,Chart.rect]; field_simp; ring
  have hh : 0 < delta (z.F d) :=
    pos_of_mul_pos_left (hd.symm ▸ mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h.2.2.2.2.1.symm))
      (sub_pos.mpr h.2.2.2.2.2)) (sq_nonneg _)
  exact ⟨infinity_regular hf hh.ne',ite_eq_left hh⟩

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
open AlignTrio
variable {f : Coeff} {p q r : Plane}

theorem normal (h : Rect f) (hl : leadingTag f = 2) (ha : angularTag f = 3) :
    0 < f 3 ∧ f 5 < 0 ∧ f 3 ≠ 1 ∧ 4*(1-f 3)*(-f 5) < (f 4)^2 := by
  obtain ⟨_,_,h3,h4,h5⟩ := h
  have hk := Binary.definite_iff.mp hl 1 0 (.inl one_ne_zero)
  have hc := Binary.definite_iff.mp hl 0 1 (.inr one_ne_zero)
  simp [Binary.halfJac,h3,h4,h5] at hk hc
  have hd : 0 < delta f := by
    by_contra hn
    have hh : angularTag f = 1 := ite_eq_right hn
    omega
  rw [horizontal_delta h3] at hd
  have he := pos_of_mul_pos_right hd (sq_nonneg _)
  simp [disc,beta,kappa,h4,h5] at he
  have hn : f 3 ≠ 1 := by intro hh; simp [kappa,hh,h4] at hd
  exact ⟨hk,hc,hn,by linarith only [he]⟩

theorem extract (hf : f ∈ U) (hr : profile f = (3,1,2,1)) (h : Rect f)
    (hp : Correct f p q) (hy : p.2 = q.2) :
    ∃ z : Data, ∃ d, z.Good ∧ 0 < d+z.b ∧ f = z.F d := by
  have hidx := (Zeros.profile_index hf).2
  simp only [profile,Zeros.counts,Prod.mk.injEq] at hr
  obtain ⟨hk,hc,hk',hB⟩ := normal h (by omega) hr.1
  obtain ⟨hp',hq',ha,h0⟩ := Trio.axes h hk hp hy
  have hs : ∃ r ∈ Zeros.sources f, r ≠ p := by
    by_contra! hn
    have he := ncard_le_ncard (show Zeros.sources f ⊆ {p} from hn)
    rw [ncard_singleton] at he; omega
  obtain ⟨r,hs,hn⟩ := hs
  have hs' : r.2 ≠ 0 := by
    rw [←hp']; exact same_y h ⟨hp.1.1,hp.1.2.1⟩ ⟨hs.1,hs.2.1⟩ hn (mul_pos hp.1.2.2 hs.2.2)
  have hx : r.1 = 0 := (mul_eq_zero.mp (by simpa [ha] using h.xy hs.1)).resolve_right hs'
  have hD := hs.2.1
  have he := congrArg Prod.fst hs.1
  have ht := hs.2.2
  rw [h.trace,hx] at ht
  obtain ⟨h7,h8,h9,h10,h11⟩ := h
  simp [vel,hom,hx] at he
  simp [det,h7,h8,h9,h10,h11,hx] at hD
  let z : Data := ⟨f 3,-f 0,f 4*r.2,-f 5*r.2^2,r.2⟩
  refine ⟨z,f 1,⟨hk,neg_pos.mpr h0,?_,hs',hk',?_⟩,?_,?_⟩
  · unfold z; linarith only [hD,he]
  · unfold z; linarith only [mul_lt_mul_of_pos_right hB (sq_pos_of_ne_zero hs')]
  · unfold z; linarith only [ht]
  funext i; fin_cases i <;> simp [z,Data.F,Chart.rect,ha,h7,h8,h9,h10,h11,hs']
  all_goals field_simp; linarith only [he]

end Chambers.AxisThree