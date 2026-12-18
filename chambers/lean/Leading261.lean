import Signs261
import Four261

/-! Definiteness of the determinant of the derivative of the
homogeneous part. These lemmas connect the chamber invariant to
the condition used in the FourCycles distribution theorem. -/
namespace Chambers.Binary

def halfJac (a b c d e f x y : ℝ) : ℝ :=
  (a*e-b*d)*x^2 + 2*(a*f-c*d)*x*y + (b*f-c*e)*y^2

variable {a b c d e f x y : ℝ}

theorem positiveClass_iff :
    leadingClass a b c d e f = 2 ↔ resultant a b c d e f < 0 ∧ 0 < orient a b c d e f := by
  by_cases hr : resultant a b c d e f < 0
  · rcases lt_or_gt_of_ne (orient_ne_zero hr) with hl|hl <;>
      simp [leadingClass,hr,hl,hl.not_gt]
  · simp [leadingClass,hr]

theorem negativeClass_iff :
    leadingClass a b c d e f = -2 ↔ resultant a b c d e f < 0 ∧ orient a b c d e f < 0 := by
  by_cases hr : resultant a b c d e f < 0
  · by_cases hl : orient a b c d e f < 0 <;> simp [leadingClass,hr,hl]
  · simp [leadingClass,hr]

theorem definite_iff :
    leadingClass a b c d e f = 2 ↔
      ∀ x y, (x ≠ 0 ∨ y ≠ 0) → 0 < halfJac a b c d e f x y := by
  rw [positiveClass_iff]
  let k := a*e-b*d
  let l := a*f-c*d
  let m := b*f-c*e
  have hs : orient a b c d e f = k + m := by unfold orient k m; ring
  rw [hs]
  change (l^2-k*m < 0 ∧ 0 < k+m) ↔
    ∀ x y, (x ≠ 0 ∨ y ≠ 0) → 0 < k*x^2+2*l*x*y+m*y^2
  constructor
  · rintro ⟨hr,ho⟩ x y hn
    have hkm : 0 < k*m := (sq_nonneg _).trans_lt (sub_neg.mp hr)
    have hk : 0 < k := by
      rcases mul_pos_iff.mp hkm with h|h
      · exact h.1
      · linarith only [h.1,h.2,ho]
    by_cases hy : y = 0
    · have hx := hn.resolve_right (not_not.mpr hy)
      simpa [hy] using mul_pos hk (sq_pos_of_ne_zero hx)
    apply (mul_pos_iff_of_pos_left hk).mp
    rw [show k*(k*x^2+2*l*x*y+m*y^2) = (k*x+l*y)^2 + (k*m-l^2)*y^2 by ring]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (mul_pos (by linarith only [hr]) (sq_pos_of_ne_zero hy))
  · intro h
    have hk : 0 < k := by simpa using h 1 0 (.inl one_ne_zero)
    have hm : 0 < m := by simpa using h 0 1 (.inr one_ne_zero)
    refine ⟨?_,add_pos hk hm⟩
    have hp := h (-l) k (.inr hk.ne')
    rw [show k*(-l)^2+2*l*(-l)*k+m*k^2 = k*(k*m-l^2) by ring] at hp
    exact sub_neg.mpr (sub_pos.mp ((mul_pos_iff_of_pos_left hk).mp hp))

theorem negdef_iff :
    leadingClass a b c d e f = -2 ↔
      ∀ x y, (x ≠ 0 ∨ y ≠ 0) → halfJac a b c d e f x y < 0 := by
  have hR : resultant d e f a b c = resultant a b c d e f := by unfold resultant; ring
  have hO : orient d e f a b c = -orient a b c d e f := by unfold orient; ring
  have hJ (x y : ℝ) : halfJac d e f a b c x y = -(halfJac a b c d e f x y) := by
    unfold halfJac; ring
  simpa only [positiveClass_iff,negativeClass_iff,hR,hO,hJ,neg_pos]
    using (definite_iff (a:=d) (b:=e) (c:=f) (d:=a) (e:=b) (f:=c))

end Chambers.Binary

namespace Chambers

theorem field_halfJac (f : Coeff) (p : Plane) :
    (field f).H p = 2 * Binary.halfJac (f 3) (f 4) (f 5) (f 9) (f 10) (f 11) p.1 p.2 := by
  unfold FourCycles.Field.H FourCycles.Field.quad FourCycles.Field.det FourCycles.Poly.quad
    FourCycles.Poly.dx FourCycles.Poly.dy field Binary.halfJac
  dsimp only
  ring

private theorem nonzero_pair (x y : ℝ) : ((x,y) : Plane) ≠ 0 ↔ x ≠ 0 ∨ y ≠ 0 := by
  change ¬ (x,y) = (0,0) ↔ _
  rw [Prod.mk.injEq]
  exact not_and_or

theorem positive_definite (f : Coeff) :
    leadingTag f = 2 ↔ (field f).positiveDefinite := by
  rw [leadingTag,Binary.definite_iff]
  constructor
  · rintro h ⟨x,y⟩ hn
    rw [field_halfJac]
    exact mul_pos (by norm_num) (h x y ((nonzero_pair x y).mp hn))
  · intro h x y hn
    have hp := h (x,y) ((nonzero_pair x y).mpr hn)
    rw [field_halfJac] at hp
    exact (mul_pos_iff_of_pos_left (by norm_num : (0:ℝ)<2)).mp hp

theorem negative_definite (f : Coeff) :
    leadingTag f = -2 ↔ ∀ p : Plane, p ≠ 0 → (field f).H p < 0 := by
  rw [leadingTag,Binary.negdef_iff]
  constructor
  · rintro h ⟨x,y⟩ hn
    rw [field_halfJac]
    exact mul_neg_of_pos_of_neg (by norm_num) (h x y ((nonzero_pair x y).mp hn))
  · intro h x y hn
    have hp := h (x,y) ((nonzero_pair x y).mpr hn)
    rw [field_halfJac] at hp
    dsimp only at hp
    linarith only [hp]

theorem angular_jacobian (f : Coeff) (p : Plane) (h : ang f p = 0) :
    2 * (turn f p + radial f (p,0)) * radial f (p,0) =
      (field f).H p * (p.1^2+p.2^2)^2 := by
  rw [field_halfJac]
  unfold turn radial Binary.halfJac
  unfold ang at h
  simp only [hom] at h ⊢
  linear_combination
    2 * (p.1*(p.1*(f 4*p.1+2*f 5*p.2)-p.2*(2*f 3*p.1+f 4*p.2)) +
         p.2*(p.1*(f 10*p.1+2*f 11*p.2)-p.2*(2*f 9*p.1+f 10*p.2)))*h

theorem negative_no_boundary_saddle (f : Coeff) (h : leadingTag f = -2)
    (z : Space) (hz : saddle f z) : 0 < z.2 := by
  obtain ⟨hd,hc,⟨hp,_⟩|⟨hw,ht⟩⟩ := hz
  · exact hp
  exfalso
  rcases z with ⟨p,w⟩
  change w = 0 at hw
  subst w
  have hn : p.1^2 + p.2^2 = 1 := by simpa using hd.1
  have hp : p ≠ 0 := by intro h; simp [h] at hn
  have h₁ := congrArg (fun t : Space => t.1.1) hc
  have h₂ := congrArg (fun t : Space => t.1.2) hc
  change (hom f p 0).1 - radial f (p,0) * p.1 = 0 at h₁
  change (hom f p 0).2 - radial f (p,0) * p.2 = 0 at h₂
  have ha : ang f p = 0 := by
    unfold ang
    linear_combination p.1*h₂ - p.2*h₁
  have he := angular_jacobian f p ha
  rw [hn,one_pow,mul_one] at he
  have hj := (negative_definite f).mp h p hp
  change 0 < turn f p * radial f (p,0) at ht
  nlinarith only [hj,ht,he,sq_nonneg (radial f (p,0))]

end Chambers
