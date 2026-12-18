import Normalize261

/-! Residual direct linear transformations of the two angular cubics.
Only the cubic with three real directions admits a nontrivial action. -/
open Set
noncomputable section
namespace Chambers.Affine

structure Stabilizes (σ : ℝ) (M : Matrix2) : Prop where
  direct : 0 < determinant M
  poly : ∀ p, canonical σ (act M p) = determinant M * canonical σ p

variable {M N : Matrix2} {u : Plane} {f g : Coeff} {σ : ℝ}

theorem Pushes.stabilizes (h : Pushes M u f g) (hm : 0 < determinant M)
    (hf : AngularNormal σ f) (hg : AngularNormal σ g) : Stabilizes σ M := by
  have hh := h.angular
  rw [(angular_iff _ _).1 hf,(angular_iff _ _).1 hg] at hh
  exact ⟨hm,hh⟩

theorem Stabilizes.pushed (h : Stabilizes σ M) (hp : Pushes M u f g)
    (hf : AngularNormal σ f) : AngularNormal σ g := by
  apply (angular_iff _ _).2
  funext p
  rw [←act_inv M p hp.nonsingular,hp.angular, h.poly, (angular_iff _ _).1 hf]

theorem Stabilizes.comp (h : Stabilizes σ M) (h' : Stabilizes σ N) :
    Stabilizes σ (compose M N) := by
  refine ⟨by rw [det_comp]; exact mul_pos h.direct h'.direct,?_⟩
  intro p
  rw [act_comp,h.poly,h'.poly,det_comp,mul_assoc]

theorem stable_id (σ : ℝ) : Stabilizes σ Id2 :=
  ⟨by norm_num [Id2,determinant,wedge], fun _ => by rw [act_id]; simp [determinant,wedge,Id2]⟩

def shiftR : Matrix2 := ((-1/2,1/2),(-3/2,-1/2))
def shiftL : Matrix2 := ((-1/2,-1/2),(3/2,-1/2))

theorem shiftR_sq : compose shiftR shiftR = shiftL := by
  ext <;> norm_num [compose,act,shiftR,shiftL]
theorem shiftL_sq : compose shiftL shiftL = shiftR := by
  ext <;> norm_num [compose,act,shiftR,shiftL]
theorem shiftR_left : compose shiftL shiftR = Id2 := by
  ext <;> norm_num [compose,act,shiftR,shiftL,Id2]
theorem shiftR_right : compose shiftR shiftL = Id2 := by
  ext <;> norm_num [compose,act,shiftR,shiftL,Id2]

theorem stable_right : Stabilizes (-1) shiftR := by
  refine ⟨by norm_num [determinant,wedge,shiftR],fun p => ?_⟩
  simp [shiftR,canonical,act,determinant,wedge]
  ring
theorem stable_left : Stabilizes (-1) shiftL := by
  rw [← shiftR_sq]
  exact stable_right.comp stable_right

theorem Stabilizes.horizontal (h : Stabilizes σ M) (hs : σ ≠ 0) (hz : M.1.2 = 0) :
    M = Id2 := by
  obtain ⟨⟨a,c⟩,⟨b,d⟩⟩ := M
  change c = 0 at hz
  subst c
  have hpos : 0 < a*d := by simpa [determinant,wedge] using h.direct
  have hf (x : ℝ) : d*((a*x+b)^2+σ*d^2) = a*d*(x^2+σ) := by
    simpa [canonical,act,determinant,wedge] using h.poly (x,1)
  have ha : a = 1 := by
    apply mul_left_cancel₀ hpos.ne'
    linear_combination (hf 1 + hf (-1))/2 - hf 0
  have hb : b = 0 := by
    apply mul_left_cancel₀ hpos.ne'
    linear_combination (hf 1 - hf (-1))/4
  subst a
  subst b
  have hdp : 0 < d := by simpa using hpos
  have hd : d^2 = 1 := by
    apply mul_left_cancel₀ (mul_ne_zero hs hdp.ne')
    linear_combination hf 0
  have hd' : d = 1 := by nlinarith only [hd,hdp]
  subst d
  rfl

theorem stable_plus : Stabilizes 1 M ↔ M = Id2 := by
  refine ⟨fun h => ?_, fun h => by rw [h]; exact stable_id 1⟩
  have hp : M.1 ≠ 0 := by
    intro hp
    have hd := h.direct
    simp [determinant,wedge,hp] at hd
  apply h.horizontal one_ne_zero
  have he : M.1.2 * sq M.1 = 0 := by
    simpa [canonical,act,sq] using h.poly (1,0)
  exact (mul_eq_zero.mp he).resolve_right (sq_pos hp).ne'

theorem stable_minus : Stabilizes (-1) M ↔ M = Id2 ∨ M = shiftR ∨ M = shiftL := by
  constructor
  · intro h
    have he : M.1.2 * (M.1.1^2 - M.1.2^2) = 0 := by
      simpa [canonical,act,sub_eq_add_neg] using h.poly (1,0)
    rcases mul_eq_zero.mp he with hz | hz
    · exact Or.inl (h.horizontal (by norm_num) hz)
    have hcases : (M.1.1 - M.1.2) * (M.1.1 + M.1.2) = 0 := by linarith only [hz]
    rcases mul_eq_zero.mp hcases with ha | ha
    · have h₁ : (compose shiftR M).1.2 = 0 := by
        unfold compose shiftR act
        linarith only [ha]
      have h₂ := (stable_right.comp h).horizontal (by norm_num) h₁
      exact Or.inr (Or.inr (by rw [← id_comp M, ← shiftR_left, associate, h₂,comp_id]))
    · have h₁ : (compose shiftL M).1.2 = 0 := by
        unfold compose shiftL act
        linarith only [ha]
      have h₂ := (stable_left.comp h).horizontal (by norm_num) h₁
      exact Or.inr (Or.inl (by rw [← id_comp M, ← shiftR_right, associate, h₂,comp_id]))
  · rintro (rfl | rfl | rfl)
    · exact stable_id _
    · exact stable_right
    · exact stable_left

end Chambers.Affine
