import Residual261
import RootBranch261
import Leading261

/-! Fix the cyclic symmetry of the three-direction angular normal
form. Outside degree -2 exactly one of the three radial coefficients
has sign opposite to the other two. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Chart
open Chambers.Affine
variable {f g : Coeff} {M N : Matrix2}

def R (f : Coeff) := change shiftR 0 f
def L (f : Coeff) := change shiftL 0 f
def Distinguished (f : Coeff) : Prop :=
  f 3 * R f 3 < 0 ∧ f 3 * L f 3 < 0

theorem rr (f : Coeff) : R (R f) = L f := by
  rw [R,R,change_linear_comp stable_right.direct.ne' stable_right.direct.ne',shiftR_sq]; rfl
theorem lr (f : Coeff) : L (R f) = f := by
  rw [L,R,change_linear_comp stable_right.direct.ne' stable_left.direct.ne',shiftR_left,change_id]
theorem ll (f : Coeff) : L (L f) = R f := by
  rw [L,L,change_linear_comp stable_left.direct.ne' stable_left.direct.ne',shiftL_sq]; rfl
theorem rl (f : Coeff) : R (L f) = f := by
  rw [R,L,change_linear_comp stable_left.direct.ne' stable_right.direct.ne',shiftR_right,change_id]

theorem rotated (h : AngularNormal (-1) f) :
    R f 3 = -(f 3+1+f 4)/2 ∧ L f 3 = -(f 3+1-f 4)/2 := by
  have hp : Pushes shiftR 0 f (R f) := change_spec _ _ _ stable_right.direct.ne'
  have hq : Pushes shiftL 0 f (L f) := change_spec _ _ _ stable_left.direct.ne'
  have ha := congrArg Prod.fst (hp.boundary (1,1))
  have hb := congrArg Prod.fst (hq.boundary (1,-1))
  obtain ⟨h1,h2,h3,h4⟩ := h
  norm_num [hom,act,shiftR,shiftL,h1,h2,h3,h4] at ha hb
  constructor <;> linarith only [ha,hb]

theorem horizontal_ne (h : AngularNormal (-1) f) (hf : f ∈ U) : f 3 ≠ 0 := by
  intro he
  exact regular_of_mem hf (1,0) (by norm_num) (by simp [hom,h.1,he])

theorem negative (h : AngularNormal (-1) f)
    (ha : f 3 < 0) (hb : R f 3 < 0) (hc : L f 3 < 0) : leadingTag f = -2 := by
  obtain ⟨he,he'⟩ := rotated h
  have hd := mul_pos (show 0 < f 3+1+f 4 by linarith only [hb,he])
    (show 0 < f 3+1-f 4 by linarith only [hc,he'])
  have hg := mul_neg_of_neg_of_pos ha (show 0 < f 3+1 by linarith only [he,he',hb,hc])
  rw [leadingTag,Binary.negativeClass_iff]
  obtain ⟨h1,h2,h3,h4⟩ := h
  simp only [h1,h2,h3,h4,Binary.resultant,Binary.orient]
  constructor
  · linarith only [mul_neg_of_neg_of_pos ha hd]
  · linarith only [hd,hg]

theorem choose_rotation (h : AngularNormal (-1) f) (hf : f ∈ U) (hl : leadingTag f ≠ -2) :
    ∃ M, Stabilizes (-1) M ∧ Distinguished (change M 0 f) := by
  have hp : Pushes shiftR 0 f (R f) := change_spec _ _ _ stable_right.direct.ne'
  have hq : Pushes shiftL 0 f (L f) := change_spec _ _ _ stable_left.direct.ne'
  have ha := horizontal_ne h hf
  have hb := horizontal_ne (stable_right.pushed hp h) (hp.regular.mpr hf)
  have hc := horizontal_ne (stable_left.pushed hq h) (hq.regular.mpr hf)
  have hn : ¬ (f 3 < 0 ∧ R f 3 < 0 ∧ L f 3 < 0) :=
    fun hh => hl (negative h hh.1 hh.2.1 hh.2.2)
  have hz : ¬ (0 < f 3 ∧ 0 < R f 3 ∧ 0 < L f 3) := by
    rintro ⟨h₁,h₂,h₃⟩
    obtain ⟨he,he'⟩ := rotated h
    linarith only [h₁,h₂,h₃,he,he']
  have hs : Distinguished f ∨ Distinguished (R f) ∨ Distinguished (L f) := by
    simp only [Distinguished,rr,rl,lr,ll,mul_neg_iff]
    grind
  rcases hs with hs|hs|hs
  · exact ⟨Id2,stable_id _,by rwa [change_id]⟩
  · exact ⟨shiftR,stable_right,hs⟩
  exact ⟨shiftL,stable_left,hs⟩

structure Frame (f : Coeff) (M : Matrix2) : Prop where
  direct : 0 < determinant M
  normal : AngularNormal (-1) (change M 0 f)
  odd : Distinguished (change M 0 f)

theorem select_frame (hf : f ∈ U) (ht : angularTag f = 3) (hl : leadingTag f ≠ -2) :
    ∃ M, Frame f M := by
  obtain ⟨M,hm,h,_⟩ := normalize hf
  simp [sigma,ht] at h
  obtain ⟨S,hs,hg⟩ := choose_rotation h ((change_U hm.ne' f).2 hf)
    (by rw [← (linear_regular_tag hf hm 0).2]; exact hl)
  refine ⟨compose S M,by rw [det_comp]; exact mul_pos hs.direct hm,?_,?_⟩
  · rw [←change_linear_comp hm.ne' hs.direct.ne']
    exact hs.pushed (change_spec _ _ _ hs.direct.ne') h
  rwa [←change_linear_comp hm.ne' hs.direct.ne']

theorem Frame.unique (h : Frame f M) (h' : Frame f N) : M = N := by
  let S := compose N (inv M)
  let g := change M 0 f
  have hs : 0 < determinant S := by
    unfold S; rw [det_comp]; exact mul_pos h'.direct (det_inv_pos h.direct)
  have hc : compose S M = N := by
    unfold S; rw [associate,inv_comp M h.direct.ne',comp_id]
  have he : change S 0 g = change N 0 f := by
    unfold g; rw [change_linear_comp h.direct.ne' hs.ne',hc]
  have hs' := (change_spec S 0 g hs.ne').stabilizes hs h.normal (he.symm ▸ h'.normal)
  have ha : Distinguished g := h.odd
  have hb : Distinguished (change S 0 g) := he.symm ▸ h'.odd
  rcases stable_minus.mp hs' with hh|hh|hh
  · rwa [hh,id_comp] at hc
  · rw [hh] at hb
    change Distinguished (R g) at hb
    simp only [Distinguished,rr,lr,mul_neg_iff] at ha hb
    grind
  rw [hh] at hb
  change Distinguished (L g) at hb
  simp only [Distinguished,ll,rl,mul_neg_iff] at ha hb
  grind

end Chambers.Chart
