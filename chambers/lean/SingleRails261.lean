import SingleWide261
import SingleStrict261
open Set
noncomputable section
namespace Chambers.Flank.Well
open Chambers.Affine
variable {v : Well} {t : ℝ}
theorem Wide.twin_good (h : v.Wide) (t : ℝ) : (v.twin t).Good := by
  have ha := h.left.trans h.lower
  have he : 0<(v.a-1)*(1+v.c) := mul_pos (sub_pos.mpr h.right) (add_pos zero_lt_one ha)
  have hd := mul_pos h.sideGap h.step
  have hk : (v.a-1)*(1+v.c)<2*(v.sideGap*v.step) := by
    have hw : v.b*(2*(v.sideGap*v.step)-(v.a-1)*(1+v.c))=(v.a+v.b)*(v.c-v.b) := by
      unfold Well.sideGap
      linear_combination (v.a*v.c-v.b)*h.step_eq
    have ht := mul_pos (add_pos (zero_lt_one.trans h.right) h.left) (sub_pos.mpr h.lower)
    rw [←hw] at ht
    exact sub_pos.mp (pos_of_mul_pos_right ht h.left.le)
  have h₁ := div_pos he hd
  have h₂ := (div_lt_iff₀ hd).mpr hk
  refine ⟨mul_pos (mul_pos (mul_pos h.step h.pos) h.left) h.sideGap,h.step,?_⟩
  change (1-(v.a-1)*(1+v.c)/(v.sideGap*v.step))^2<1
  nlinarith only [mul_pos h₁ (sub_pos.mpr h₂)]

theorem Wide.slant_lt (h : v.Wide) (he : t^2<v.width) : v.b<v.slant t := by
  apply (lt_div_iff₀ h.sideGap).mpr
  unfold Well.sideGap
  nlinarith only [h.gapTail he]

theorem Wide.cross_pos (h : v.Wide) (he : t^2<v.width) : 0<(v.twin t).cross := by
  have hv := h.sideGap.ne'
  have hu : (v.twin t).cross*(v.b*v.sideGap^2)=v.step*v.a*v.c*(v.tail t+v.b^2)^2 := by
    unfold Twin.Pair.cross twin
    dsimp only
    field_simp
    rcases (unit_iff _).mp h.unit with hg|hg <;> simp [tail,A,Well.sideGap,hg] <;> ring
  have hm := mul_pos (mul_pos (mul_pos h.step (zero_lt_one.trans h.right)) (h.left.trans h.lower))
    (sq_pos_of_pos (h.gapTail he))
  rw [←hu] at hm
  exact pos_of_mul_pos_left hm (mul_nonneg h.left.le (sq_nonneg _))

theorem Wide.delta_neg (h : v.Wide) (he : t^2<v.width) : Chambers.delta (v.ear t)<0 := by
  have hd : Chambers.delta (v.ear t)=v.step^4*(t^2-v.width)*((1+v.p)*(v.tail t+v.b^2))^2 := by
    rw [h.ear_eq]
    rcases (unit_iff _).mp h.unit with hg|hg <;>
      simp [Chambers.delta,Binary.delta,A,tail,Well.sideGap,width,hg] <;>ring
  rw [hd]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (pow_pos h.step _) (sub_neg.mpr he))
    (sq_pos_of_pos (mul_pos (add_pos zero_lt_one h.pos) (h.gapTail he)))

theorem Wide.twin_rail (h : v.Wide) (he : t^2<v.width) : (v.twin t).RailData := by
  have hn : v.g≠0 := fun e => by have hu := h.unit; rw [e,abs_zero] at hu; exact zero_ne_one hu
  have hh : (v.twin t).μ≠0 := by
    rw [slope]
    exact mul_ne_zero (neg_ne_zero.mpr hn) (h.left.trans (h.slant_lt he)).ne'
  exact ⟨h.twin_good t,hh,h.cross_pos he,
    ((v.twin t).delta_eq _ 0).trans_ne (h.delta_neg he).ne⟩

theorem Wide.twin_one (h : v.Wide) (he : t^2<v.width) : angularTag ((v.twin t).form 0)=1 := by
  rw [(v.twin t).angle_static 0 (v.shiftTime t-(v.twin t).β)]
  change (if 0<Chambers.delta (v.ear t) then 3 else 1)=1
  rw [ite_eq_right (h.delta_neg he).not_gt]

theorem Wide.mass (h : v.Wide) : 0<v.measure := by
  unfold measure
  have hp := h.pos
  have ha := sub_pos.mpr h.right
  have hb := h.left
  have hc := hb.trans h.lower
  positivity
theorem Wide.balance (h : v.Wide) : (v.twin v.seed).criterion*v.sideGap = -v.score*v.measure := by
  have ha := (sub_pos.mpr h.right).ne'
  have hb := (add_pos zero_lt_one h.left).ne'
  have hc := (add_pos zero_lt_one (h.left.trans h.lower)).ne'
  have hn := h.sideGap.ne'
  have hs := h.step.ne'
  have hp := h.left.ne'
  simp only [Twin.Pair.criterion,twin,score,testScore,measure,sub_sub_cancel]
  field_simp
  unfold Well.step
  field_simp
  rcases (unit_iff _).mp h.unit with hg|hg <;>
    simp [tail,Well.sideGap,seed,T,A,hg] <;>ring
theorem Wide.focal (h : v.Wide) : (v.twin v.seed).quantity<0 ↔ 0<v.score := by
  rw [←Twin.Pair.negative_iff (h.twin_good _)]
  constructor
  · intro hn
    have he := mul_neg_of_neg_of_pos hn h.sideGap
    rw [h.balance] at he
    exact neg_neg_iff_pos.mp (neg_of_mul_neg_left he h.mass.le)
  intro hp
  have he := mul_neg_of_neg_of_pos (neg_neg_of_pos hp) h.mass
  rw [←h.balance] at he
  exact neg_of_mul_neg_left he h.sideGap.le

end Chambers.Flank.Well