import SpokeChart261
open Set Filter
noncomputable section
namespace Chambers.Flank.Well
open Chambers.Affine Wheel
variable {v : Well} {t : ℝ}

def seat (v : Well) (t : ℝ) :=
  -v.g*((v.a-1)*(v.a+v.b)/(v.a*v.step*(v.tail t+v.b^2)))

theorem Base.pin (h : v.Base) (he : t^2<v.width) :
    act (v.axes t) ((v.twin t).notch (v.seat t))+v.middle=v.pole v.a := by
  have h₁ := h.step.ne'
  have h₂ := h.sideGap.ne'
  have h₃ := (h.gapTail he).ne'
  have h₄ := (zero_lt_one.trans h.right).ne'
  rcases (unit_iff _).mp h.unit with hg|hg <;>
    ext <;> simp [Twin.Pair.notch,act,axes,middle,pole,twin,seat,hg] <;>
    field_simp <;> unfold Well.sideGap <;> ring

theorem Base.active (h : v.Base) (he : t^2<v.width) :
    (v.twin t).Hub (v.shiftTime t) (v.seat t) := by
  have hf := h.sec_pair he
  have hv : vel (-v.F t) (v.pole v.a)=0 := by
    rw [Node.neg_vel,neg_eq_zero,←v.cord.2.2.1]
    exact Flank.zero h.unit (v.data.poles h.roots _).2.2.1
  let q := (v.twin t).notch (v.seat t)
  have hu := (frame_zeros hf q).mp ((h.pin he).symm ▸ hv)
  have hd : 0<(v.twin t).μ*v.seat t := by
    have h₁ := h.left.trans (h.slant_lt he)
    have h₂ : 0<(v.a-1)*(v.a+v.b)/(v.a*v.step*(v.tail t+v.b^2)) :=
      div_pos (mul_pos (sub_pos.mpr h.right) (add_pos (zero_lt_one.trans h.right) h.left))
        (mul_pos (mul_pos (zero_lt_one.trans h.right) h.step) (h.gapTail he))
    rw [slope,seat]
    rcases (unit_iff _).mp h.unit with hg|hg <;> simp only [hg,neg_neg,neg_one_mul,one_mul,neg_mul_neg]
      <;> exact mul_pos h₁ h₂
  exact ((h.twin_rail he).of_active hu (right_ne_zero_of_mul hd.ne') (le_add_of_nonneg_right hd.le)).1

theorem Base.seat_trace (h : v.Base) (he : t^2<v.width) :
    (v.twin t).traceR (v.shiftTime t) (v.seat t)= -tr (v.F t) (v.pole v.a) := by
  change tr (v.ear t) _ = _
  rw [←((h.sec_pair he).eigenvalues _).1,h.pin he,negate_trace]

def Route (h : v.Base) (he : t^2<v.width) := (h.twin_rail he).route (h.twin_one he)

theorem Base.seen (h : v.Base) (he : t^2<v.width) (ht : 0<v.shiftTime t)
    (ho : Tests.At (v.F t) v.M) : v.shiftTime t∈(Route h he).seen := by
  have hf := h.sec_pair he
  have hm := ho.rev.push hf.inverse
  rw [←h.ear_base (t:=t),act_add,inv_act _ _ hf.nonsingular] at hm
  simp only [add_neg_cancel_right] at hm
  exact (h.twin_rail he).mark_seen (h.twin_one he) ht hm

theorem Base.works (h : v.Base) (he : t^2<v.width) (ht : 0<v.shiftTime t) (hu : t<0)
    (hv : tr (v.F t) (v.pole v.a)<0) (ho : Tests.At (v.F t) v.M) : (Route h he).Works := by
  have hs := (h.seat_trace he).symm ▸ neg_pos.mpr hv
  exact (h.twin_rail he).sufficient (h.twin_one he) (h.favourable he hu)
    ht.le (h.active he) hs.le le_rfl (.inl hs) (h.seen he ht ho)

end Chambers.Flank.Well