import SingleStream261
open Set
noncomputable section
namespace Chambers.Flank.Well
open Chambers.Affine
variable {v : Well}
def indexM (v : Well) := v.p*(v.a-1)*(1+v.b)*(1+v.c)
theorem Wide.mark_test (h : v.Wide) :
    vel (v.F v.seed) v.M=0 ∧ tr (v.F v.seed) v.M=0 ∧ det (v.F v.seed) v.M=v.indexM := by
  rw [F,v.terms h.unit]
  rcases (unit_iff _).mp h.unit with hg|hg <;>
    simp [vel,hom,tr,det,Offset.Raw.make,M,pole,indexM,data,T,seed,A,Binest.Data.E,Binest.Data.J,hg,
      Prod.ext_iff] <;>repeat' constructor
  all_goals ring
theorem Wide.mark_pos (h : v.Wide) : 0<v.indexM :=
  mul_pos (mul_pos (mul_pos h.pos (sub_pos.mpr h.right)) (add_pos zero_lt_one h.left))
    (add_pos zero_lt_one (h.left.trans h.lower))

theorem Wide.factor (h : v.Wide) :
    Hopf.first (v.F v.seed) v.M * Real.sqrt v.indexM = v.score := by
  have he := h.mark_test.2.2
  let R := Real.sqrt v.indexM
  have hh : R^2=v.indexM := Real.sq_sqrt h.mark_pos.le
  have hr : R≠0 := (Real.sqrt_pos.mpr h.mark_pos).ne'
  let B := v.seed-(1+2*v.p)*v.g
  let C := (-v.p-1)*v.g^2+v.seed*v.g-v.p*v.a*v.b*v.c
  have hm : 0<v.M.2 := by simp [M,pole]
  have ha := Tests.modal (p:=v.raw v.seed) h.mark_test.2.1 (he.symm ▸ h.mark_pos) hm.ne'
  have ht : Hopf.first (v.F v.seed) v.M =
      B/R*(-v.p+C/R^2)-v.g/R+2*(C/R^2)*(v.g/R) := by
    unfold Hopf.first F
    rw [ha,FourCycles.Focus.General.D4_formula]
    unfold Tests.model
    rw [show det (v.raw v.seed).make v.M=v.indexM from he,v.terms h.unit]
    simp only [M,pole,inv_one,mul_one,div_one]
    unfold B C R;ring
  change _*R=_
  rw [ht]
  field_simp
  rw [hh]
  have h₁ := (sub_pos.mpr h.right).ne'
  have h₂ := (add_pos zero_lt_one h.left).ne'
  have h₃ := (add_pos zero_lt_one (h.left.trans h.lower)).ne'
  unfold B C indexM score testScore seed A T
  rcases (unit_iff _).mp h.unit with hg|hg <;> rw [hg] <;> field_simp <;> ring

theorem Wide.dark_score (h : v.Wide) (hs : v.seed^2<v.width) (ha : v.A<0) (hb : v.seed<0) :
    0<v.score := by
  have ho : Tests.cone (v.raw v.seed) := by
    rw [v.terms h.unit]
    refine ⟨?_,.inl ⟨neg_neg_of_pos h.pos,hb,?_⟩⟩
    · have hw := mul_pos_of_neg_of_neg hb ha
      unfold Offset.Raw.N A at *
      dsimp
      linarith only [hw]
    unfold width at hs
    dsimp
    linarith only [hs]
  have hh := h.mark_test
  have hx := Tests.positive ho hh.1 (show 0<v.M.2 by simp [M,pole]) hh.2.1 (hh.2.2.symm ▸ h.mark_pos)
  rw [←h.factor]
  exact mul_pos hx (Real.sqrt_pos.mpr h.mark_pos)
end Chambers.Flank.Well