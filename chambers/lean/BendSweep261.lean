import BendSet261
open Set
noncomputable section
namespace Chambers.Flank.Well
open Chambers.Affine Wheel
variable (v : Well) (t : ℝ) (f : Coeff)
def centerField := change (inv (v.axes t)) (-act (inv (v.axes t)) v.M) (-f)
variable {v t f}
private theorem h₁ : (1:ℝ)^2=1 := by norm_num
theorem Base.origin_frame (h : v.Base) (he : t^2<v.width) :
    Pushes (v.axes t) v.M (v.origin t) (-v.F t) := by
  have hc := ((v.twin t).frame h₁ (v.shiftTime t-(v.twin t).β)).inverse.comp (h.sec_pair he)
  have hi : inv (Twin.Pair.reflect 1)=Id2 := by norm_num [inv,adj,Twin.Pair.reflect,Id2,determinant,wedge]
  rw [hi,comp_id,act_id,show -((-1,0):Plane)=(1,0) by simp,h.ear_base] at hc
  exact hc

theorem Base.center_frame (h : v.Base) (he : t^2<v.width) (f : Coeff) :
    Pushes (inv (v.axes t)) (-act (inv (v.axes t)) v.M) (-f) (v.centerField t f) :=
  change_spec _ _ _ (inv_nondegenerate _ (h.back he).ne)

variable {z s : ℝ} {K : Set Plane}
def sweep (v : Well) (t z s : ℝ) := v.centerField t (v.tuck t z s).bend
namespace Bend
variable (h : Bend v t z K) (hs : s∈Icc 0 (v.window t z))
include h hs
theorem pushline (q : Plane) : vel (v.sweep t z s) q=vel (v.origin t) q-(s*v.light t z q) • q := by
  let p := act (v.axes t) q+v.M
  have he : act (inv (v.axes t)) p + -act (inv (v.axes t)) v.M=q := by
    unfold p;rw [act_add,inv_act _ _ (h.base.back h.gap).ne,add_neg_cancel_right]
  have hc := (h.base.center_frame h.gap (v.tuck t z s).bend).forward p
  rw [he,Node.neg_vel,h.base.perturb (h.room hs),neg_add_rev,act_add,act_neg,
    act_scale,show p-v.M=act (v.axes t) q by simp [p],inv_act _ _ (h.base.back h.gap).ne] at hc
  have hh := (h.base.origin_frame h.gap).inverse.forward p
  rw [he,Node.neg_vel] at hh
  rw [←hh] at hc
  change vel (v.sweep t z s) q= -((s*v.light t z q) • q)+vel (v.origin t) q at hc
  simpa only [sub_eq_add_neg,add_comm] using hc

theorem sweep_rate : tr (v.sweep t z s) 0=2*(v.window t z-s)*v.weight z ∧ 0<det (v.sweep t z s) 0 := by
  obtain ⟨a,b⟩ := (h.base.center_frame h.gap (v.tuck t z s).bend).eigenvalues v.M
  rw [add_neg_cancel,negate_trace] at a
  rw [add_neg_cancel,Node.neg_det] at b
  have hu := (h.frame hs).eigenvalues ((v.tuck t z s).lift v.M)
  rw [(v.tuck t z s).down (h.room hs).gain (h.room hs).speed,smul_tr,smul_det,(h.pin hs).1] at hu
  unfold sweep
  rw [a,b,hu.1,hu.2,←mul_neg,deformed,←shift_eq _ (h.shape hs),h.time hs]
  exact ⟨rfl,mul_pos (sq_pos_of_pos (h.room hs).speed) ((h.shape hs).mark_index _)⟩

theorem finite_sweep : (zeros (v.sweep t z s)).Finite := by
  have hf := finite_push (h.frame hs) (finite_scale (h.room hs).speed.ne' ((h.shape hs).finite (v.knob t z s)))
  have hh := finite_scale (by norm_num : (-1:ℝ)≠0) hf
  rw [neg_one_smul] at hh
  exact finite_push (h.base.center_frame h.gap _) hh

theorem recover (hu : Tests.At (v.sweep t z s) 0) : Tests.At (v.deformed t z s) (v.stage t z s).M := by
  have hc := h.base.center_frame h.gap (v.tuck t z s).bend
  have hk := hu.push hc.inverse
  rw [act_zero,zero_add,act_neg,neg_neg,inv_act _ _ hc.nonsingular] at hk
  have hv := hk.rev
  rw [neg_neg] at hv
  have hh := hv.push (h.frame hs).inverse
  let u := v.tuck t z s
  have he : act (inv u.map) v.M + -act (inv u.map) u.offset=(v.stage t z s).M := by
    have ht := u.down (h.room hs).gain (h.room hs).speed v.M
    rw [(h.pin hs).1] at ht
    rw [←ht,act_add,inv_act _ _ (h.frame hs).nonsingular,add_neg_cancel_right]
  rw [he] at hh
  have hb := at_scale (inv_ne_zero (h.room hs).speed.ne') hh
  rwa [inv_smul_smul₀ (h.room hs).speed.ne'] at hb

theorem works (w : v.Fork t) (hw : v.p*(w.l-1)<1) (hu : s<v.window t z) :
    (Route (h.shape hs) (h.narrow hs)).Works := by
  have ht := mul_pos (mul_pos (by norm_num : (0:ℝ)<2) (sub_pos.mpr hu))
    (h.base.weight (h.base.left.trans h.edge.1))
  have hd := h.sweep_rate hs
  have hc := h.base.twin_rail h.gap
  have hh : Tests.At (v.sweep t z s) 0 :=
    Spoke.contain h.guard h.regular (by rw [origin,Twin.Pair.turn_trace];exact w.positive h.base)
      hd.2 (hd.1.symm ▸ ht) (h.finite_sweep hs) (hc.mark_finite h₁ _) (h.pushline hs)
      (fun p hp => mul_nonneg hs.1 (h.glow p hp).le)
  rw [←h.time hs] at ht
  exact (h.shape hs).works (h.narrow hs) (pos_of_mul_pos_right ht (h.room hs).speed.le)
    (w.damping h.base h.edge hw hs) (h.saddle hs w) (h.recover hs hh)
end Bend
end Chambers.Flank.Well