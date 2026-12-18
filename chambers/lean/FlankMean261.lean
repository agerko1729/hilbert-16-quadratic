import FlankDisplay261
import FlankMass261
open Set
noncomputable section
namespace Chambers.Flank.Well
open Chambers.Affine
variable {v : Well} {t : ℝ}
theorem Base.q (h : v.Base) (t : ℝ) : (v.raw t).q= -v.p := by rw [v.terms h.unit]
theorem Base.mix (h : v.Base) (t : ℝ) : (v.raw t).B=t := by rw [v.terms h.unit]
theorem Base.d (h : v.Base) (t : ℝ) : (v.raw t).d=v.T := by rw [v.terms h.unit]
theorem Base.amp (h : v.Base) (t : ℝ) : (1+2*(v.raw t).q)*(v.raw t).g=v.A := by
  rw [v.terms h.unit];dsimp;unfold A;ring
namespace Fork
variable (w : Fork v t) (h : v.Base)
theorem left : 0<w.l := zero_lt_one.trans w.lo
theorem middle : 0<w.n := w.left.trans w.lt
include w h in
theorem negative : t<0 := by rw [w.prod];exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos h.polar) w.left) w.middle

def both : (Tests.chart (v.raw t)).BothRoots where
  r := w.n⁻¹
  s := w.l⁻¹
  hr := inv_pos.mpr w.middle
  hrs := (inv_lt_inv₀ w.middle w.left).mpr w.lt
  B_ne := (h.mix t).trans_ne (w.negative h).ne
  sum := by
    change (v.raw t).d= -(v.raw t).B*_
    rw [h.d,h.mix,w.sum]
    have he := w.left.ne'
    have hf := w.middle.ne'
    conv_rhs => enter [1,1];rw [w.prod]
    field_simp
  prod := by
    change (1+2*(v.raw t).q)*(v.raw t).g= -(v.raw t).B*_ * _
    rw [h.amp,h.mix]
    have he := w.left.ne'
    have hf := w.middle.ne'
    conv_rhs => enter [1,1,1];rw [w.prod]
    field_simp
include h in
theorem bound (he : v.p≠1) (ho : occupied (v.F t) v.M) : v.p*(w.l-1)<1 := by
  let u := w.both h
  have hp := Tests.Both.regular u (.inl (neg_neg_of_pos h.pos)) (neg_injective.ne he)
  have hK : u.params.K=w.n/w.l := by
    change w.l⁻¹/w.n⁻¹=w.n/w.l
    simp [div_eq_mul_inv,mul_comm]
  have hm : (u.change.map v.M).2=w.n := by
    rw [u.ordinate]
    change (1:ℝ)⁻¹/w.n⁻¹=w.n
    simp
  have hy : 0<(u.change.map v.M).2 := hm.symm ▸ w.middle
  have hv : u.params.K<(u.change.map v.M).2 := by
    rw [hK,hm];exact div_lt_self w.middle w.lo
  change v.M∈(field (v.raw t).make).marks at ho
  rw [Tests.spec] at ho
  obtain ⟨G,hG⟩ := u.change.mark ho
  obtain ⟨g,_⟩ := u.params.graph_of_nest hp hy hG
  have hh := ChamberInputs.Flank.mass g hp.1 (neg_neg_of_pos h.pos) hv
  rw [hm,hK] at hh
  change 0<w.n/w.l*(1- -v.p)+ -v.p*w.n at hh
  have ht : 0<(w.n/w.l)*(1-v.p*(w.l-1)) := by
    convert hh using 1
    have hn := w.left.ne'
    field_simp;ring
  exact sub_pos.mp (pos_of_mul_pos_right ht (div_pos w.middle w.left).le)
end Fork
end Chambers.Flank.Well