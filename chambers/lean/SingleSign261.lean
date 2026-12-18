import SingleMeet261
open Set
noncomputable section
namespace Chambers.Flank.Well
variable {w : Well}
def negate (v : Well) : Well := {v with g:= -v.g}
theorem negate_terms (v : Well) : v.negate.A= -v.A ∧ v.negate.T= -v.T ∧ v.negate.seed= -v.seed ∧
    v.negate.score= -v.score := by
  simp [negate,A,T,seed,score,testScore]
  constructor <;> ring
theorem Inlet.thresh (h : w.Inlet) (ha : 0<w.A) : w.seed< -w.A := by
  by_cases hp : 0<w.seed
  · have hv : w.negate.Wide := ⟨h.pos,by simp [negate,h.unit],h.right,h.left,h.lower⟩
    obtain ⟨he,_,hs,ht⟩ := w.negate_terms
    have hm := hv.dark_score (by rw [hs,neg_sq];exact h.gap)
      (by rw [he];exact neg_neg_of_pos ha) (by rw [hs];exact neg_neg_of_pos hp)
    rw [ht] at hm
    linarith only [h.merit,hm]
  have hs : -1<w.testScore := by
    have hu (x:ℝ) (hx:0<x) : 1/(1+x)<1 := (div_lt_one (add_pos zero_lt_one hx)).mpr (lt_add_of_pos_right _ hx)
    unfold testScore
    linarith only [h.pos,one_div_pos.mpr (sub_pos.mpr h.right),hu _ h.left,hu _ (h.left.trans h.lower)]
  by_contra! ht
  have hh := mul_nonneg (show 0≤w.seed+w.A by linarith only [ht]) (show 0≤w.testScore+1 by linarith only [hs])
  have he := h.merit
  unfold seed at hp hh
  unfold score at he
  linarith only [hp,hh,he]
theorem Inlet.lim (h : w.Inlet) (ha : 0≤w.A) :
    w.Stream ∨ (0<w.A ∧ w.seed< -w.A ∧ w.traceSeed w.a≤0) := by
  rcases ha.eq_or_lt with ha|ha
  · have ht := h.other
    rw [barrier,←ha,zero_mul] at ht
    left;apply h.fails <;> rw [←ha,zero_mul]
    · linarith only [ht]
    exact .inl (by linarith only [ht])
  have ht := h.thresh ha
  rcases lt_or_ge 0 (w.traceSeed w.a) with hp|hp
  · left
    refine ⟨h,hp,.inl ?_⟩
    have he := neg_neg_of_pos (h.left.trans h.lower)
    rw [h.toWide.flow he.ne]
    exact mul_pos (div_pos_of_neg_of_neg (by linarith only [he]) he)
      (by linarith only [mul_neg_of_pos_of_neg ha he,ht,ha])
  exact .inr ⟨ha,ht,hp⟩
end Chambers.Flank.Well