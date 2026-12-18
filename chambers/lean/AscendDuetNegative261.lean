import AscendDuetRatio261
import AscendDuetCold261

/-! The far negative equilibrium is unique and has positive
    Jacobian determinant, without any hypotheses on nearer zeros. -/
open Set
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles (Params)
open FourCycles.Confinement (slope slope_deriv)
variable {p : Params} {x y : ℝ} {b : FourCycles.Positive.Profile} (h : Cold p b)
include h

theorem Cold.decline (ha : 1+p.q<p.A*p.k) : StrictAntiOn (forceRatio p) (Ioi 1) := by
  have hf (u : ℝ) (hu : u∈Ioi (1:ℝ)) := negative_ratio h.toLargerSide h.repr ha h.shift h.high hu
  refine strictAntiOn_of_deriv_neg (convex_Ioi _) (fun x hx => (hf x hx).choose_spec.1.continuousAt.continuousWithinAt) ?_
  intro y hy
  obtain ⟨D,he,hD⟩ := hf y (interior_subset hy)
  rwa [he.deriv]

theorem Cold.nearCurve (ha : p.A*p.k≤1+p.q) (hy : y≤ -1) : y*slope p y<p.R y :=
  curved h.repr h.theta.le (by linarith) (curve_left h.pos h.left h.right ha hy)

theorem Cold.far (hy : y< -1) (he : p.R y=0) (hx : x<y) : p.R x<0 := by
  rcases le_or_gt (p.A*p.k) (1+p.q) with ha|ha
  · have hd : StrictAntiOn (fun y => p.R y/y) (Iic (-1)) :=
      decreasing (convex_Iic _) (fun _ hy => ne_of_lt (lt_of_le_of_lt hy (by norm_num))) (fun _ hy => h.nearCurve ha hy)
    have hg := hd (hx.trans hy).le hy.le hx
    change p.R y/y<p.R x/x at hg
    rw [he,zero_div] at hg
    exact (div_pos_iff.mp hg).resolve_left (by rintro ⟨_,hh⟩;linarith) |>.1
  have hg := h.decline ha (show 1< -y by linarith) (show 1< -x by linarith) (neg_lt_neg hx)
  simp only [forceRatio,neg_neg,he,zero_div] at hg
  exact (div_neg_iff.mp hg).resolve_left (by
    rintro ⟨_,hv⟩;exact hv.not_ge (mul_nonneg (by linarith) (by linarith [h.pos]))) |>.1

theorem Cold.negative (hy : y< -1) (he : p.R y=0) : 0<slope p y := by
  rcases le_or_gt (p.A*p.k) (1+p.q) with ha|ha
  · have hd := h.nearCurve ha hy.le
    rw [he] at hd
    exact pos_of_mul_neg_right hd (by linarith)
  have ht := (hasDerivAt_id (-y))
  have hd := (slope_deriv p (show y≠0 by linarith)).comp_of_eq (-y) ht.neg (by simp)
  have hp : 0<(-y-1)*(p.A+ -y) := mul_pos (by linarith) (by linarith [h.pos])
  have hk : HasDerivAt (forceRatio p) (-slope p y/((-y-1)*(p.A+ -y))) (-y) := by
    apply (hd.div ((ht.sub_const 1).mul (ht.const_add p.A)) hp.ne').congr_deriv
    simp only [Function.comp_apply,Pi.neg_apply,id_eq,neg_neg,he,zero_mul,sub_zero,Pi.mul_apply]
    field_simp
  obtain ⟨D,hD,h₁⟩ := negative_ratio h.toLargerSide h.repr ha h.shift h.high (x:= -y) (by linarith)
  rw [hD.unique hk] at h₁
  linarith only [(div_lt_iff₀ hp).mp h₁]

theorem Cold.outside {m : Plane} (hm : m∈p.flipped.field.marks) (hy : 0<m.2) :
    p.flipped.A<m.2 := by
  have ha : p.flipped.α<0 := by
    rw [(p.flipped_residues h.pos).1]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (div_pos h.secondary (add_pos zero_lt_one h.pos))) h.pos
  have hp := h.toLargerSide.mirror.hp
  rcases Params.sign_of_upper_mark hp hy hm with he|he|he
  · exact (ha.not_gt he.2).elim
  · exact (ha.ne he.2).elim
  have ht := he.1
  rw [Params.mark_trace hp hy ((FourCycles.disk_marks _).subset_good hm).1,Params.h,div_pos_iff_of_pos_right hy] at ht
  exact sub_pos.mp (pos_of_mul_pos_left ht (by linarith))

theorem Cold.beyond {m : Plane} (hm : m∈p.flipped.field.marks) (hy : 0<m.2) (hz : m.2<x) :
    p.flipped.R x<0 := by
  have he := (axis_zero h.toLargerSide.mirror ((FourCycles.disk_marks _).subset_good hm).1).2.2.1
  have ha := h.outside hm hy
  change 1/p.A<m.2 at ha
  have hv : -p.A*m.2< -1 := by linarith only [(div_lt_iff₀ h.pos).mp ha]
  rw [p.flipped_R h.pos.ne',div_eq_zero_iff] at he
  rw [p.flipped_R h.pos.ne']
  exact div_neg_of_neg_of_pos (h.far hv (he.resolve_right (pow_ne_zero _ h.pos.ne'))
    (mul_lt_mul_of_neg_left hz (neg_neg_of_pos h.pos))) (sq_pos_of_pos h.pos)

end Chambers.Ascend.Duets
