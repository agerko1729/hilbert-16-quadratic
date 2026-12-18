import SpokeSeat261
open Set Filter
noncomputable section
namespace Chambers.Flank.Well
open Chambers.Affine Wheel
variable {v : Well} {t : ℝ}
private theorem h₁ : (1:ℝ)^2=1 := by norm_num

theorem shift_eq (v : Well) (h : v.Base) (t : ℝ) : v.shiftTime t= -tr (v.F t) v.M := by
  rw [M,v.trace_at h.unit,shiftTime];ring

theorem Fork.duration (w : v.Fork t) : v.shiftTime t=v.A*(w.l-1)*(w.n-1) := by
  unfold shiftTime
  linear_combination -w.sum-w.prod

theorem Fork.positive (w : v.Fork t) (h : v.Base) : 0<v.shiftTime t := by
  rw [w.duration]
  exact mul_pos (mul_pos h.polar (sub_pos.mpr w.lo)) (sub_pos.mpr (w.lo.trans w.lt))

theorem Fork.saddle (w : v.Fork t) (h : v.Base) : tr (v.F t) (v.pole v.a)<0 := by
  have hh := zero_lt_one.trans h.right
  have hv : tr (v.F t) (v.pole v.a)*v.a= -v.A*(v.a-w.l)*(v.a-w.n) := by
    rw [v.trace_at h.unit]
    field_simp
    linear_combination v.a*w.sum+w.prod
  have hu := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos h.polar)
    (sub_pos.mpr (w.lt.trans w.hi))) (sub_pos.mpr w.hi)
  rw [←hv] at hu
  exact neg_of_mul_neg_left hu hh.le

def imageF (v : Well) (t : ℝ) := reflect (-v.F t)

theorem Base.entrance (h : v.Base) (he : t^2<v.width) (hf : v.F t∈U) :
    JoinedIn U (v.imageF t) ((v.twin t).turn (v.shiftTime t)) := by
  have hm := (h.sec_pair he).comp (mirror_push (-v.F t))
  have hs : 0<determinant (compose mirror2 (v.axes t)) := by
    rw [det_comp]
    exact mul_pos_of_neg_of_neg (by norm_num [mirror2,determinant,wedge]) (h.back he)
  have hu : reflect (-v.F t)∈U := (mirror_push _).regular.mpr
    ((orient_regular (true,false) _).mpr hf)
  have hj := (hm.joined hs (hm.regular.mp hu)).symm
  exact hj.trans (((v.twin t).frame h₁ _).joined (by rw [Twin.Pair.direct];exact zero_lt_one) hj.target_mem)

theorem Base.sizes (h : v.Base) (he : t^2<v.width) :
    sizes ((v.twin t).turn (v.shiftTime t)) 0=sizes (v.F t) v.M := by
  have hu := ((v.twin t).frame h₁ (v.shiftTime t-(v.twin t).β)).sizes_eq (1,0)
  have hv := (h.sec_pair he).sizes_eq (1,0)
  rw [Twin.Pair.base h₁] at hu
  rw [h.ear_base,←sizes_neg] at hv
  exact hu.symm.trans hv

theorem Full.chooses (h : v.Full t) : (Route h.1 h.2.1).Chooses (v.imageF t) := by
  obtain ⟨w⟩ := h.2.2.1
  have hj := h.1.entrance h.2.1 h.2.2.2.1
  let L := Route h.1 h.2.1
  let s := v.shiftTime t
  have hs : 0<s := w.positive h.1
  have hd : (sizes (L.F s) 0).2=2 := congrArg Prod.snd ((h.1.sizes h.2.1).trans h.2.2.2.2)
  have hv := (occupied_focus (occupied_iff.mpr (by rw [hd];norm_num : (sizes (L.F s) 0).2≠0))).2
  change tr ((v.twin t).turn s) 0^2<4*det ((v.twin t).turn s) 0 at hv
  rw [Twin.Pair.turn_trace,Twin.Pair.turn_index,←(h.1.twin_rail h.2.1).squared] at hv
  have hu : 0≤(v.twin t).cap := Real.sqrt_nonneg _
  have hk : s<(v.twin t).cap := by nlinarith only [hu,hs,hv]
  have hc := Spoke.Route.ok_of_count (L:=L) ⟨hs,hk⟩ hj.target_mem hd
  exact (hc.chosen hj.target_mem).prepend hj

end Chambers.Flank.Well