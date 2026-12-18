import SpokeFrame261
open Set
noncomputable section
namespace Chambers.Flank.Well
open Chambers.Affine
variable {v : Well} {t : ℝ}

theorem Base.twin_good (h : v.Base) (t : ℝ) : (v.twin t).Good := by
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

def slant (v : Well) (t : ℝ) := (v.tail t+v.a*v.b*v.c)/v.sideGap

theorem slope (v : Well) (t : ℝ) : (v.twin t).μ = -v.g*v.slant t := by
  dsimp [twin,slant];ring

theorem Base.slant_lt (h : v.Base) (he : t^2<v.width) : v.b<v.slant t := by
  apply (lt_div_iff₀ h.sideGap).mpr
  unfold Well.sideGap
  nlinarith only [h.gapTail he]

theorem Base.cross_pos (h : v.Base) (he : t^2<v.width) : 0<(v.twin t).cross := by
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

theorem Base.delta_neg (h : v.Base) (he : t^2<v.width) : Chambers.delta (v.ear t)<0 := by
  have hd : Chambers.delta (v.ear t)=v.step^4*(t^2-v.width)*((1+v.p)*(v.tail t+v.b^2))^2 := by
    rw [h.ear_eq]
    rcases (unit_iff _).mp h.unit with hg|hg <;>
      simp [Chambers.delta,Binary.delta,A,tail,Well.sideGap,width,hg] <;>ring
  rw [hd]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (pow_pos h.step _) (sub_neg.mpr he))
    (sq_pos_of_pos (mul_pos (add_pos zero_lt_one h.pos) (h.gapTail he)))

theorem Base.twin_rail (h : v.Base) (he : t^2<v.width) : (v.twin t).RailData := by
  have hn : v.g≠0 := fun e => by have hu := h.unit; rw [e,abs_zero] at hu; exact zero_ne_one hu
  have hh : (v.twin t).μ≠0 := by
    rw [slope]
    exact mul_ne_zero (neg_ne_zero.mpr hn) (h.left.trans (h.slant_lt he)).ne'
  exact ⟨h.twin_good t,hh,h.cross_pos he,
    ((v.twin t).delta_eq _ 0).trans_ne (h.delta_neg he).ne⟩

theorem Base.twin_one (h : v.Base) (he : t^2<v.width) : angularTag ((v.twin t).form 0)=1 := by
  rw [(v.twin t).angle_static 0 (v.shiftTime t-(v.twin t).β)]
  change (if 0<Chambers.delta (v.ear t) then 3 else 1)=1
  rw [ite_eq_right (h.delta_neg he).not_gt]

theorem Base.favourable (h : v.Base) (he : t^2<v.width) (ht : t<0) : (v.twin t).Favourable := by
  have hs := h.slant_lt he
  rcases (unit_iff _).mp h.unit with hg|hg
  · left
    have hh : 0<1-v.p := by
      have hc := h.polar
      rw [A,hg,mul_one] at hc
      linarith
    have hd : (v.twin t).offsetR=v.step*((v.slant t-v.b)*(v.slant t+v.b)+(1-v.p)*(v.tail t+v.b^2)) := by
      rw [Twin.Pair.offsetR,slope,hg]
      dsimp [twin,Well.sideGap]
      ring
    rw [hd]
    exact (mul_pos h.step (add_pos (mul_pos (sub_pos.mpr hs) (add_pos (h.left.trans hs) h.left))
      (mul_pos hh (h.gapTail he)))).le
  right
  rw [slope,hg,neg_neg,one_mul]
  exact ⟨h.left.trans hs,(mul_pos h.step (sub_pos.mpr (ht.trans (mul_pos h.polar h.left)))).le⟩

end Chambers.Flank.Well