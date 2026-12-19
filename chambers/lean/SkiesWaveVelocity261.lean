import SkiesWaveMotion261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave
variable {p z:ℝ} {x:Box}
@[simp] theorem zeroA (x:Box):G x (a x)=0:=by simp [G]
@[simp] theorem zeroB (x:Box):G x (b x)=0:=by simp [G]
@[simp] theorem zeroC (x:Box):G x (-c x)=0:=by simp [G]
namespace Range
variable (h:Range p x)
include h
theorem cb:0<c x-a x+b x-t p x:=by
  have hp:=h.aligned
  apply pos_of_mul_pos_right _ h.kp.le
  simp only [r,k,T] at hp ⊢
  linarith only [hp,h.lower,h.time,h.gap,mul_pos h.power h.time]
theorem node (he:G x z=0) (hz:0<z):0<M p x z:=by
  apply pos_of_mul_pos_right _ (add_pos hz h.time).le
  rw [h.match₀,he,zero_add];exact mul_pos h.pos hz
theorem order (hz:b x≤z):0<M' p x z:=by
  unfold M' T;linarith only [h.cb,hz]
theorem tilt (he:G x z=0) (hz:b x≤z):change p x z<0:=by
  have hp:=h.gap.trans_le hz
  have hi:=h.node he hp
  have hb:=mul_pos (add_pos zero_lt_one hp) (add_pos (mul_pos (by norm_num : (0:ℝ)<2) hi) (mul_pos hp (h.order hz)))
  rw [change_eq,he,mul_zero];linarith only [hb,mul_pos (mul_pos h.power hp) hi]
theorem left:0<da p x:=div_pos (neg_pos.mpr (h.tilt (zeroA x) h.outer.le)) (mul_pos h.ab h.ac)
theorem middle:db p x<0:=div_neg_of_neg_of_pos (h.tilt (zeroB x) le_rfl) (mul_pos h.ab h.bc)
theorem right:0<dc p x:=by
  have hm:0<M p x (-c x):=by
    apply pos_of_mul_neg_right _ (show -c x+t p x≤0 by linarith only [h.time,h.taper])
    rw [h.match₀,zeroC,zero_add];exact mul_neg_of_pos_of_neg h.pos (neg_neg_of_pos h.cp)
  have hj:M' p x (-c x)<0:=by unfold M' T;linarith only [h.cp,h.ap,h.gap,h.time]
  have hb:=mul_pos (sub_pos.mpr h.side) (add_pos (mul_pos (by norm_num : (0:ℝ)<2) hm) (mul_pos_of_neg_of_neg (neg_neg_of_pos h.cp) hj))
  apply div_pos _ (mul_pos h.ac h.bc)
  rw [change_eq,zeroC];linarith only [hb,mul_pos (mul_pos h.power h.cp) hm]
end Range
end Chambers.Skies.Median.Coast.Wave