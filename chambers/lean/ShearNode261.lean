import Source261

/-! Ray-preserving shear for three real directions at infinity. -/
open Set
noncomputable section
namespace Chambers.Node
open Chambers.Affine

private theorem change_zero_tag {M : Matrix2} {f : Coeff} (hM : 0 < determinant M)
    (hf : leadingTag f = 0) : leadingTag (change M 0 f) = 0 := by
  let g := change M 0 f
  have he (p : Plane) : determinant (SaddleForm.matrix g (act M p) 0) =
      determinant (SaddleForm.matrix f p 0) := by
    have hd := det_comp M (inv M)
    rw [comp_inv _ hM.ne',show determinant Id2 = 1 by norm_num [determinant,Id2,wedge]] at hd
    unfold g change
    rw [SaddleForm.left_deriv,SaddleForm.right_deriv,inv_act _ _ hM.ne',zero_smul,add_zero,
      mul_left_comm,←hd,mul_one]
  rcases leadingTag_cases g with hx|hx|hx
  · have hm : leadingTag f = -2 := (SaddleForm.neg_iff _).mpr (by
      intro p hp
      rw [←he]
      exact (SaddleForm.neg_iff _).mp hx _ (SaddleForm.nonzero_act hM.ne' hp))
    omega
  · exact hx
  · have hm : leadingTag f = 2 := (positive_definite _).mpr (by
      intro p hp
      rw [←SaddleForm.at_zero,←he,SaddleForm.at_zero]
      exact (positive_definite _).mp hx _ (SaddleForm.nonzero_act hM.ne' hp))
    omega

theorem Rising.three {f : Coeff} {p : Plane} (h : Rising f p)
    (hl : LeadingRegular f) (ht : leadingTag f = 0) :
    ¬badInfinity f ∧ angularTag f = 3 := by
  let M := rotate p
  have hm := rotate_pos h.1
  have hp := change_spec M 0 f hm.ne'
  let g := change M 0 f
  have hq : (Affine.sq p)⁻¹ • act M p = (1,0) := by
    have he : act M p = (Affine.sq p,0) := by ext <;> simp [act,M,rotate,Affine.sq] <;> ring
    rw [he]; simp [(sq_pos h.1).ne']
  have hr := (h.push hp).scale (inv_ne_zero (sq_pos h.1).ne')
  rw [hq] at hr
  have hg : LeadingRegular g := by
    intro q hq he
    have hs := hp.inverse.boundary q
    rw [he,act_zero] at hs
    exact hl _ (hp.inverse.act_ne hq) hs
  have hd : 0 < delta g := rising_delta hr hg (change_zero_tag hm ht)
  have hi : ¬badInfinity f := fun hb => infinity_regular hg hd.ne' (hp.infinity hb)
  exact ⟨hi,(infinity_tags (joined_infinity_change hi hm)).2.trans (ite_eq_left hd)⟩

namespace Shear

def M (e : Plane) (t : ℝ) : Matrix2 :=
  ((1-t*e.1*e.2,-t*e.2^2),(t*e.1^2,1+t*e.1*e.2))

theorem unit (e : Plane) : M e 0 = Id2 := by simp [M,Id2]

theorem detM (e : Plane) (t : ℝ) : determinant (M e t) = 1 := by
  unfold determinant M wedge
  ring

theorem map (e : Plane) (t : ℝ) (v : Plane) : act (M e t) v = v + (t*wedge e v) • e := by
  ext <;> simp [act,M,wedge] <;> ring

theorem sign (e : Plane) (t : ℝ) (v : Plane) :
    wedge (act (M e t) v) v = t*(wedge e v)^2 := by unfold act M wedge; ring

theorem slope (e : Plane) (t : ℝ) (A : Matrix2) :
    trace (compose (M e t) A) = trace A + t*wedge e (act A e) := by
  unfold trace compose M act wedge
  ring

theorem flow (e : Plane) (t : ℝ) (A : Matrix2) :
    wedge e (act (compose (M e t) A) e) = wedge e (act A e) := by
  rw [act_comp]
  unfold wedge act M
  ring

theorem rising {f : Coeff} {e : Plane} (h : Rising f e) (t : ℝ) :
    Rising (leftPair f (M e t)) e := by
  have he : hom (leftPair f (M e t)) e 0 = hom f e 0 := by
    rw [SaddleForm.left_spec,map,show wedge e (hom f e 0) = 0 from h.2.1,
      mul_zero,zero_smul,add_zero]
  have ht : turn (leftPair f (M e t)) e = turn f e - t*Affine.sq e*ang f e := by
    rw [←dang_turn,←dang_turn]
    simp only [dang,ang,SaddleForm.left_spec]
    simp [hom,act,M,Affine.sq,perp]
    ring
  rw [h.2.1,mul_zero,sub_zero] at ht
  simpa only [Rising,ang,radial,he,ht] using h

theorem roots {f : Coeff} {e : Plane} (hl : LeadingRegular f)
    (he : leadingTag f = -2 ∨ leadingTag f = 0 ∧ Rising f e) (t : ℝ) :
    ¬badInfinity (leftPair f (M e t)) ∧ angularTag (leftPair f (M e t)) = 3 := by
  have h₀ : 0 < determinant (M e t) := by rw [detM]; norm_num
  have ht := left_tag h₀ f
  rcases he with hn|⟨hn,hr⟩
  · exact ⟨SaddleForm.infinity_good (ht.trans hn),ite_eq_left (negative_delta_pos _ (ht.trans hn))⟩
  · exact (rising hr t).three (left_regular h₀.ne' hl) (ht.trans hn)

theorem reach {f : Coeff} {p : Plane} (h : Source f p) (hf : Focus (jac f p))
    (hi : ¬badInfinity f) (hn : angularTag f = 3) :
    ∃ g, At g p ∧ JoinedIn (turnRegion f p) f g := by
  have hl := ((infinity_regular_iff _).mp hi).1
  obtain ⟨e,he,he'⟩ : ∃ e : Plane, e ≠ 0 ∧
      (leadingTag f = -2 ∨ leadingTag f = 0 ∧ Rising f e) := by
    rcases h.tag hl with ht|ht
    · exact ⟨(1,0),by simp,.inl ht⟩
    obtain ⟨e,hr⟩ := rising_of_tags hi ht hn
    exact ⟨e,hr.1,.inr ⟨ht,hr⟩⟩
  let A := jac f p
  let m := wedge e (act A e)
  have hm : 0 < A.1.2*m := hf.sign he
  have hm' : m ≠ 0 := right_ne_zero_of_mul hm.ne'
  have hd : 0 < determinant A := by rw [determinant_jac]; exact h.2.1
  let u := (2*determinant A+2)/m
  have hu : u*m = 2*determinant A+2 := div_mul_cancel₀ _ hm'
  have hua : 0 < A.1.2*u :=
    Pair.Patch.sign_cross (k:=m) (by rwa [mul_comm]) (by rw [mul_comm,hu]; positivity)
  let F := fun t : ℝ => leftPair f (M e (t*u))
  have hF : Continuous F := SaddleForm.left_cont continuous_const (by unfold M; fun_prop)
  have ht : 0 < trace A := h.2.2.1
  have hj : JoinedIn (turnRegion f p) f (leftPair f (M e u)) := by
    apply JoinedIn.ofLine hF.continuousOn (by simp [F,unit,left_id]) (by simp [F])
    rintro _ ⟨t,ht',rfl⟩
    obtain ⟨h₁,h₂⟩ := roots hl he' (t*u)
    apply turn_left h (by rw [detM]; norm_num) _ h₁ (h₂.trans hn.symm)
    · intro hg
      have hs := hg.sign he
      rw [flow] at hs
      exact Pair.Patch.sign_cross (k:=m) (by rwa [mul_comm]) (by rwa [mul_comm])
    · intro z
      rw [sign]
      have heq : A.1.2 * (t*u*wedge e z ^ 2) = t*(A.1.2*u)*wedge e z ^ 2 := by ring
      rw [heq]
      exact mul_nonneg (mul_nonneg ht'.1 hua.le) (sq_nonneg _)
    · rw [slope,mul_assoc,hu]
      exact add_pos_of_pos_of_nonneg ht (mul_nonneg ht'.1 (by positivity))
  refine ⟨_,hj.target_mem.2.1.node ?_,hj⟩
  rw [jac_left,Focus,det_comp,detM,slope,hu]
  change ¬ (trace A + (2*determinant A + 2))^2 < 4*(1*determinant A)
  nlinarith only [hd,ht,sq_nonneg (trace A+2*determinant A)]

end Shear
end Chambers.Node
