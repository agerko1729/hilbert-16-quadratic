import SaddleFrames261

/-! Outside the positive leading class there is at most one saddle direction
on the equator. If it exists, some other direction is an equilibrium there. -/
noncomputable section
namespace Chambers.Affine

theorem Pushes.quad_det {M : Matrix2} {u : Plane} {f g : Coeff}
    (h : Pushes M u f g) (p : Plane) : (field g).H (act M p) = (field f).H p := by
  rw [h.unique (change_spec M u f h.nonsingular),change,←SaddleForm.at_zero,
    SaddleForm.left_deriv,SaddleForm.right_deriv,zero_smul,add_zero,
    inv_act M p h.nonsingular,SaddleForm.at_zero]
  rw [mul_left_comm,←det_comp,comp_inv M h.nonsingular]
  simp [determinant,wedge,Id2]

theorem Pushes.not_positive {M : Matrix2} {u : Plane} {f g : Coeff}
    (h : Pushes M u f g) (hl : leadingTag f ≠ 2) : leadingTag g ≠ 2 := by
  intro he
  apply hl
  apply (positive_definite f).mpr
  intro p hp
  rw [←h.quad_det p]
  exact (positive_definite g).mp he _ (h.act_ne hp)

end Chambers.Affine

namespace Chambers.Equator
open Chambers.Affine

private theorem pivot {a b c e j : ℝ} (ha : 0 < a*(e-a))
    (hn : Binary.quad a b c (-j) e ≠ 0)
    (hl : Binary.leadingClass a b c 0 e j ≠ 2) :
    (e-a)*Binary.quad (e-a) (j-b) (-c) (-j) e < 0 := by
  have hk : 0 < a*e := by nlinarith only [ha,sq_nonneg a]
  have hr : 0 < a*Binary.quad a b c (-j) e := by
    rcases lt_or_gt_of_ne (mul_ne_zero (left_ne_zero_of_mul ha.ne') hn) with h|h
    · exfalso
      apply hl
      apply Binary.positiveClass_iff.mpr
      unfold Binary.quad at h
      have hm : 0 < b*j-c*e := by
        by_contra! hc
        nlinarith only [h,mul_nonpos_of_nonneg_of_nonpos hk.le hc,sq_nonneg (a*j)]
      constructor
      · unfold Binary.resultant
        linarith only [h]
      · unfold Binary.orient
        linarith only [hk,hm]
    exact h
  have he : Binary.quad (e-a) (j-b) (-c) (-j) e = -Binary.quad a b c (-j) e := by
    unfold Binary.quad
    ring
  rw [he]
  rcases mul_pos_iff.mp ha with ⟨hh,hv⟩|⟨hh,hv⟩
  · exact mul_neg_of_pos_of_neg hv (neg_neg_of_pos ((mul_pos_iff_of_pos_left hh).mp hr))
  have hc : Binary.quad a b c (-j) e < 0 :=
    ((mul_pos_iff.mp hr).resolve_left fun h => hh.not_gt h.1).2
  exact mul_neg_of_neg_of_pos hv (neg_pos.mpr hc)

private theorem roots {d e j B C : ℝ} (he : 0 < e*d)
    (hp : d*Binary.quad d B C (-j) e < 0) :
    (∃ x, Binary.quad d B C x 1 = 0) ∧
    ∀ x y : ℝ, y ≠ 0 → Binary.quad d B C x y = 0 → 0 < (e*x+j*y)*(2*d*x+B*y) := by
  have hd : 0 < B^2-4*d*C := by
    by_contra! hc
    unfold Binary.quad at hp
    nlinarith only [hp,sq_nonneg (2*d*j-B*e),
      mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg e)]
  obtain ⟨v,w,_,hw⟩ := Binary.two_roots (right_ne_zero_of_mul he.ne') hd
  refine ⟨⟨v,(hw v).mpr (.inl rfl)⟩,?_⟩
  intro x y hy hx
  apply (mul_pos_iff_of_pos_left he).mp
  have hid : e*d*((e*x+j*y)*(2*d*x+B*y)) =
      (d*(e*x+j*y))^2 - d*Binary.quad d B C (-j) e*y^2 := by
    unfold Binary.quad at *
    linear_combination d*e^2*hx
  rw [hid]
  exact sub_pos.mpr (lt_of_lt_of_le (mul_neg_of_neg_of_pos hp (sq_pos_of_ne_zero hy))
    (sq_nonneg _))

theorem horizontal {f : Coeff} (hi : ¬ badInfinity f) (hl : leadingTag f ≠ 2)
    (ha : ang f (1,0) = 0) (hs : 0 < turn f (1,0) * radial f ((1,0),0)) :
    (∃ x, ang f (x,1) = 0) ∧
    ∀ p : Plane, ang f p = 0 → 0 < turn f p * radial f (p,0) → p.2 = 0 := by
  have hz : f 9 = 0 := by simpa [ang,hom] using ha
  have hs' : 0 < f 3*(f 10-f 3) := by simpa [turn,radial,hom,mul_comm] using hs
  have he : 0 < f 10*(f 10-f 3) := by nlinarith only [hs',sq_nonneg (f 10-f 3)]
  have hn : Binary.quad (f 3) (f 4) (f 5) (-f 11) (f 10) ≠ 0 := by
    intro heq
    apply (infinity_regular_iff _).mp hi |>.1 (-f 11,f 10)
      (fun h => (left_ne_zero_of_mul he.ne') (congrArg Prod.snd h))
    apply Prod.ext
    · simpa [hom,Binary.quad] using heq
    · simp [hom,hz]; ring
  unfold leadingTag at hl
  rw [hz] at hl
  obtain ⟨⟨x,hx⟩,hv⟩ := roots he (pivot hs' hn hl)
  have hq (x y : ℝ) : ang f (x,y) =
      y*Binary.quad (f 10-f 3) (f 11-f 4) (-f 5) x y := by
    unfold ang hom Binary.quad
    rw [hz]
    ring
  refine ⟨⟨x,by rw [hq,hx,mul_zero]⟩,?_⟩
  rintro ⟨x,y⟩ h hh
  by_contra hne
  rw [hq] at h
  have hx := (mul_eq_zero.mp h).resolve_left hne
  have ht := hv x y hne hx
  unfold Binary.quad at hx
  have h₁ : turn f (x,y) = -(x^2+y^2)*(2*(f 10-f 3)*x+(f 11-f 4)*y) := by
    unfold turn
    rw [hz]
    linear_combination 3*x*hx
  have h₂ : radial f ((x,y),0) = (x^2+y^2)*(f 10*x+f 11*y) := by
    unfold radial hom
    rw [hz]
    linear_combination -x*hx
  rw [h₁,h₂] at hh
  nlinarith only [hh,mul_nonneg (sq_nonneg (x^2+y^2)) ht.le]

theorem single {f : Coeff} (hi : ¬ badInfinity f) (hl : leadingTag f ≠ 2)
    {p : Plane} (hp : p ≠ 0) (ha : ang f p = 0) (hs : 0 < turn f p * radial f (p,0)) :
    (∃ v, wedge p v ≠ 0 ∧ ang f v = 0) ∧
    ∀ q : Plane, ang f q = 0 → 0 < turn f q * radial f (q,0) → wedge p q = 0 := by
  let M : Matrix2 := (p,perp p)
  have hm : determinant M ≠ 0 := by
    change wedge p (perp p) ≠ 0
    rw [wedge_perp]
    exact (sq_pos hp).ne'
  have h₁ : act M (1,0) = p := by simp [M,act]
  have h₂ : act (inv M) p = (1,0) := by rw [←h₁,inv_act M _ hm]
  let g := change (inv M) 0 f
  have h : Pushes (inv M) 0 f g := change_spec _ _ _ (inv_nondegenerate M hm)
  have hr := h.angular p
  rw [h₂,ha,mul_zero] at hr
  have hr' := h.positive_ratio hp ha hs
  rw [h₂] at hr'
  obtain ⟨⟨x,hx⟩,hy⟩ := horizontal (mt h.inverse.infinity hi) (h.not_positive hl) hr hr'
  constructor
  · refine ⟨act M (x,1),?_,?_⟩
    · rw [←h₁,act_wedge]
      simpa [wedge] using hm
    have he := h.angular (act M (x,1))
    rw [inv_act M _ hm,hx] at he
    exact (mul_eq_zero.mp he.symm).resolve_left h.nonsingular
  intro q hq hr
  by_cases hz : q = 0
  · simp [hz,wedge]
  have hc := hy (act (inv M) q) (by rw [h.angular,hq,mul_zero])
    (h.positive_ratio hz hq hr)
  have he := act_wedge (inv M) p q
  rw [h₂] at he
  have hw : wedge (1,0) (act (inv M) q) = 0 := by simp [wedge,hc]
  rw [hw] at he
  exact (mul_eq_zero.mp he.symm).resolve_left h.nonsingular

end Chambers.Equator