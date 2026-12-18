import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equilibrium directions at infinity

The angular equation is a binary cubic. Its discriminant detects a
multiple *real* projective root. The usual resultant of the two
quadratic components can vanish even when they have no common real
projective root. The exceptional case consists of proportional forms
with at least one definite. We keep this case in the zero-degree class.
-/

namespace Chambers.Binary

def quad (a b c x y : ℝ) : ℝ := a*x^2 + b*x*y + c*y^2

def cubic (a b c d x y : ℝ) : ℝ := a*x^3 + b*x^2*y + c*x*y^2 + d*y^3

/-- Derivative of the cubic in the angular tangent direction. -/
def turn (a b c d x y : ℝ) : ℝ :=
  x * quad b (2*c) (3*d) x y - y * quad (3*a) (2*b) c x y

def delta (a b c d : ℝ) : ℝ :=
  b^2*c^2 - 4*a*c^3 - 4*b^3*d - 27*a^2*d^2 + 18*a*b*c*d

def resultant (a b c d e f : ℝ) : ℝ :=
  (a*f-c*d)^2 - (a*e-b*d)*(b*f-c*e)

/-- Four times the oriented area factor for the second harmonics of the pair. -/
def orient (a b c d e f : ℝ) : ℝ := (a-c)*e + b*(f-d)

def Common (a b c d e f : ℝ) : Prop :=
  ∃ x y, (x ≠ 0 ∨ y ≠ 0) ∧ quad a b c x y = 0 ∧ quad d e f x y = 0

variable {a b c d e f x y : ℝ}

theorem resultant_of_common (h : Common a b c d e f) :
    resultant a b c d e f = 0 := by
  obtain ⟨x,y,hn,hp,hq⟩ := h
  unfold quad at hp hq
  by_cases hx : x = 0
  · have hy := hn.resolve_left (not_not.mpr hx)
    subst x
    have hc : c = 0 := by simpa [hy] using hp
    have hf : f = 0 := by simpa [hy] using hq
    simp [resultant, hc, hf]
  by_cases hy : y = 0
  · subst y
    have ha : a = 0 := by simpa [hx] using hp
    have hd : d = 0 := by simpa [hx] using hq
    simp [resultant, ha, hd]
  have h1 : (a*e-b*d)*x + (a*f-c*d)*y = 0 := by
    apply (mul_eq_zero.mp (show y * _ = 0 from ?_)).resolve_left hy
    linear_combination a*hq - d*hp
  have h2 : (a*f-c*d)*x + (b*f-c*e)*y = 0 := by
    apply (mul_eq_zero.mp (show x * _ = 0 from ?_)).resolve_left hx
    linear_combination f*hp - c*hq
  apply (mul_eq_zero.mp (show x * _ = 0 from ?_)).resolve_left hx
  unfold resultant
  linear_combination (a*f-c*d)*h2 - (b*f-c*e)*h1

/-- Unless the coefficient rows are dependent, a vanishing resultant
produces a real projective root via the row minors. -/
theorem proportional_of_no_common (h : ¬ Common a b c d e f)
    (hr : resultant a b c d e f = 0) :
    a*e-b*d = 0 ∧ a*f-c*d = 0 ∧ b*f-c*e = 0 := by
  unfold resultant at hr
  have hu : a*e-b*d = 0 := by
    by_contra hh
    apply h
    refine ⟨-(a*f-c*d), a*e-b*d, .inr hh, ?_, ?_⟩
    · unfold quad
      linear_combination a*hr
    · unfold quad
      linear_combination d*hr
  have hv : a*f-c*d = 0 := by simpa [hu] using hr
  refine ⟨hu,hv,?_⟩
  by_contra hh
  apply h
  refine ⟨b*f-c*e, -(a*f-c*d), .inl hh, ?_, ?_⟩
  · unfold quad
    linear_combination c*hr
  · unfold quad
    linear_combination f*hr

private theorem dependent_root (ha : a ≠ 0)
    (h1 : a*e-b*d = 0) (h2 : a*f-c*d = 0)
    (hg : 4*a*c ≤ b^2) : Common a b c d e f := by
  let t := Real.sqrt (b^2-4*a*c)
  have ht : t^2 = b^2-4*a*c := Real.sq_sqrt (sub_nonneg.mpr hg)
  have hp : quad a b c (t-b) (2*a) = 0 := by
    unfold quad
    linear_combination a*ht
  refine ⟨t-b,2*a,.inr (mul_ne_zero (by norm_num) ha),hp,?_⟩
  apply (mul_eq_zero.mp (show a * _ = 0 from ?_)).resolve_left ha
  unfold quad at hp ⊢
  linear_combination d*hp + (t-b)*(2*a)*h1 + (2*a)^2*h2

theorem definite_of_no_common (h : ¬ Common a b c d e f)
    (hr : resultant a b c d e f = 0) :
    b^2 < 4*a*c ∨ e^2 < 4*d*f := by
  obtain ⟨h1,h2,_⟩ := proportional_of_no_common h hr
  by_cases ha : a = 0
  · have hd : d ≠ 0 := by
      intro hh
      apply h
      exact ⟨1,0,.inl one_ne_zero,by simp [quad,ha],by simp [quad,hh]⟩
    right
    apply lt_of_not_ge
    intro hg
    have h1' : d*b-e*a = 0 := by linear_combination -h1
    have h2' : d*c-f*a = 0 := by linear_combination -h2
    obtain ⟨x,y,hn,hq,hp⟩ := dependent_root hd h1' h2' hg
    exact h ⟨x,y,hn,hp,hq⟩
  · exact .inl (lt_of_not_ge fun hg => h (dependent_root ha h1 h2 hg))

theorem no_zero_of_definite (h : b^2 < 4*a*c) (hn : x ≠ 0 ∨ y ≠ 0) :
    quad a b c x y ≠ 0 := by
  intro hp
  unfold quad at hp
  by_cases hy : y = 0
  · have hx := hn.resolve_right (not_not.mpr hy)
    have ha : a = 0 := by simpa [hy,hx] using hp
    rw [ha] at h
    nlinarith only [h,sq_nonneg b]
  have hk : (2*a*x+b*y)^2 + (4*a*c-b^2)*y^2 = 0 := by
    linear_combination 4*a*hp
  have hh := mul_pos (sub_pos.mpr h) (sq_pos_of_ne_zero hy)
  exact (add_pos_of_nonneg_of_pos (sq_nonneg _) hh).ne' hk

/-- Real regularity of the leading pair is an open condition, even at
proportional definite forms. -/
theorem no_common_iff :
    ¬ Common a b c d e f ↔
      resultant a b c d e f ≠ 0 ∨ b^2 < 4*a*c ∨ e^2 < 4*d*f := by
  constructor
  · intro h
    by_cases hr : resultant a b c d e f = 0
    · exact .inr (definite_of_no_common h hr)
    · exact .inl hr
  · rintro (h|h|h) hw
    · exact h (resultant_of_common hw)
    · obtain ⟨_,_,hn,hp,_⟩ := hw
      exact no_zero_of_definite h hn hp
    · obtain ⟨_,_,hn,_,hq⟩ := hw
      exact no_zero_of_definite h hn hq

/-- At a nonzero direction tangential degeneracy agrees with vanishing
of both partial derivatives, using Euler's identity in degree three. -/
theorem double_iff (hn : x ≠ 0 ∨ y ≠ 0) :
    (cubic a b c d x y = 0 ∧ turn a b c d x y = 0) ↔
    (quad (3*a) (2*b) c x y = 0 ∧ quad b (2*c) (3*d) x y = 0) := by
  have ht : x^2+y^2 ≠ 0 := by
    rcases hn with hx|hy
    · exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg y)).ne'
    · exact (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero hy)).ne'
  unfold turn cubic quad
  constructor
  · rintro ⟨hp,hq⟩
    constructor
    · apply (mul_eq_zero.mp (show (x^2+y^2) * _ = 0 from ?_)).resolve_left ht
      linear_combination 3*x*hp - y*hq
    · apply (mul_eq_zero.mp (show (x^2+y^2) * _ = 0 from ?_)).resolve_left ht
      linear_combination 3*y*hp + x*hq
  · rintro ⟨hp,hq⟩
    constructor
    · linear_combination (x/3)*hp + (y/3)*hq
    · linear_combination x*hq - y*hp

theorem partial_resultant (a b c d : ℝ) :
    resultant (3*a) (2*b) c b (2*c) (3*d) = -3 * delta a b c d := by
  unfold resultant delta
  ring

theorem delta_eq_zero_iff :
    delta a b c d = 0 ↔
      ∃ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) ∧ cubic a b c d x y = 0 ∧ turn a b c d x y = 0 := by
  constructor
  · intro h
    have hr : resultant (3*a) (2*b) c b (2*c) (3*d) = 0 := by
      rw [partial_resultant,h,mul_zero]
    have hc : Common (3*a) (2*b) c b (2*c) (3*d) := by
      by_contra hh
      obtain ⟨h1,_,h3⟩ := proportional_of_no_common hh hr
      rcases definite_of_no_common hh hr with ha|hd
      · nlinarith only [h1,ha]
      · nlinarith only [h3,hd]
    obtain ⟨x,y,hn,hx,hy⟩ := hc
    exact ⟨x,y,hn,(double_iff hn).mpr ⟨hx,hy⟩⟩
  · rintro ⟨x,y,hn,hx,hy⟩
    have hc : Common (3*a) (2*b) c b (2*c) (3*d) :=
      ⟨x,y,hn,(double_iff hn).mp ⟨hx,hy⟩⟩
    have hr := resultant_of_common hc
    rw [partial_resultant] at hr
    linarith only [hr]

/-- Complete the square in the row minors. -/
theorem definite_resultant (h : b^2 < 4*a*c) : 0 ≤ resultant a b c d e f := by
  have ha : a ≠ 0 := by
    intro hh
    rw [hh] at h
    nlinarith only [h,sq_nonneg b]
  have id : 4*a^2 * resultant a b c d e f =
      (2*a*(a*f-c*d)-b*(a*e-b*d))^2 + (4*a*c-b^2)*(a*e-b*d)^2 := by
    unfold resultant
    ring
  have lhs : 0 ≤ 4*a^2 * resultant a b c d e f := by
    rw [id]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr h.le) (sq_nonneg _))
  exact nonneg_of_mul_nonneg_right lhs (mul_pos (by norm_num) (sq_pos_of_ne_zero ha))

theorem definite_resultant' (h : e^2 < 4*d*f) : 0 ≤ resultant a b c d e f := by
  have he : resultant a b c d e f = resultant d e f a b c := by
    unfold resultant
    ring
  rw [he]
  exact definite_resultant h

theorem orient_ne_zero (h : resultant a b c d e f < 0) : orient a b c d e f ≠ 0 := by
  intro he
  have id : resultant a b c d e f = (a*f-c*d)^2 + (a*e-b*d)^2 := by
    unfold resultant
    unfold orient at he
    linear_combination -(a*e-b*d)*he
  rw [id] at h
  exact h.not_ge (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Leading class defined by minors. This definition needs no winding integral. -/
noncomputable def leadingClass (a b c d e f : ℝ) : ℤ :=
  if resultant a b c d e f < 0 then
    if orient a b c d e f < 0 then -2 else 2
  else 0

noncomputable def angularClass (a b c d : ℝ) : ℕ :=
  if 0 < delta a b c d then 3 else 1

section Topology
open Filter
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {A B C D E F : X → ℝ}

/-- Apply on the subtype of regular parameters. -/
theorem leadingClass_locallyConstant (hA : Continuous A) (hB : Continuous B)
    (hC : Continuous C) (hD : Continuous D) (hE : Continuous E) (hF : Continuous F)
    (hn : ∀ z, ¬ Common (A z) (B z) (C z) (D z) (E z) (F z)) :
    IsLocallyConstant (fun z => leadingClass (A z) (B z) (C z) (D z) (E z) (F z)) := by
  let R := fun z => resultant (A z) (B z) (C z) (D z) (E z) (F z)
  let L := fun z => orient (A z) (B z) (C z) (D z) (E z) (F z)
  have hr : Continuous R := by unfold R resultant; fun_prop
  have hl : Continuous L := by unfold L orient; fun_prop
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun z => ?_
  change ∀ᶠ w in 𝓝 z, (if R w < 0 then (if L w < 0 then (-2 : ℤ) else 2) else 0) =
     if R z < 0 then (if L z < 0 then -2 else 2) else 0
  rcases lt_trichotomy (R z) 0 with h|h|h
  · have he : L z ≠ 0 := orient_ne_zero h
    have h' := hr.continuousAt.eventually_lt continuousAt_const h
    rcases lt_or_gt_of_ne he with hL|hL
    · filter_upwards [h', hl.continuousAt.eventually_lt continuousAt_const hL] with w hw hm
      simp only [ite_eq_left hw,ite_eq_left h,ite_eq_left hm,ite_eq_left hL]
    · filter_upwards [h', continuousAt_const.eventually_lt hl.continuousAt hL] with w hw hm
      simp only [ite_eq_left hw,ite_eq_left h,ite_eq_right hm.not_gt,ite_eq_right hL.not_gt]
  · have hh : ¬ R z < 0 := not_lt.mpr h.ge
    rcases definite_of_no_common (hn z) h with hp|hq
    · have hp' : ∀ᶠ w in 𝓝 z, B w ^ 2 < 4 * A w * C w :=
        ((hB.pow 2).continuousAt).eventually_lt
          ((continuous_const.mul hA).mul hC).continuousAt hp
      filter_upwards [hp'] with w hw
      have hw' : 0 ≤ R w := definite_resultant hw
      simp only [ite_eq_right hh,ite_eq_right hw'.not_gt]
    · have hq' : ∀ᶠ w in 𝓝 z, E w ^ 2 < 4 * D w * F w :=
        ((hE.pow 2).continuousAt).eventually_lt
          ((continuous_const.mul hD).mul hF).continuousAt hq
      filter_upwards [hq'] with w hw
      have hw' : 0 ≤ R w := definite_resultant' hw
      simp only [ite_eq_right hh,ite_eq_right hw'.not_gt]
  · filter_upwards [continuousAt_const.eventually_lt hr.continuousAt h] with w hw
    simp only [ite_eq_right h.not_gt,ite_eq_right hw.not_gt]

theorem angularClass_locallyConstant (hA : Continuous A) (hB : Continuous B)
    (hC : Continuous C) (hD : Continuous D)
    (hn : ∀ z, delta (A z) (B z) (C z) (D z) ≠ 0) :
    IsLocallyConstant (fun z => angularClass (A z) (B z) (C z) (D z)) := by
  let Q := fun z => delta (A z) (B z) (C z) (D z)
  have hq : Continuous Q := by unfold Q delta; fun_prop
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun z => ?_
  change ∀ᶠ w in 𝓝 z, (if 0 < Q w then (3 : ℕ) else 1) = if 0 < Q z then 3 else 1
  have hz : Q z ≠ 0 := hn z
  rcases lt_or_gt_of_ne hz with h|h
  · filter_upwards [hq.continuousAt.eventually_lt continuousAt_const h] with w hw
    simp only [ite_eq_right hw.not_gt,ite_eq_right h.not_gt]
  · filter_upwards [continuousAt_const.eventually_lt hq.continuousAt h] with w hw
    simp only [ite_eq_left hw,ite_eq_left h]

end Topology

end Chambers.Binary
