import SpokeResponse261
import BendScore261

/-! The endpoint of the radial deformation is strictly inside
    the weak-focus region selected by the score test. -/
open Set
noncomputable section
namespace Chambers.Flank.Well
open Chambers.Affine Wheel
variable {v : Well} {t z s : ℝ} {K : Set Plane}
namespace Bend
variable (h : Bend v t z K) (hs : s∈Icc 0 (v.window t z))
include h hs
theorem calls (hu : 0<s) : Caller (-(v.deformed t z s)) (v.stage t z s).M := by
  have hh := radial_call h.guard h.regular (h.pushline hs) (fun p hp => mul_pos hu (h.glow p hp))
  have hf := h.base.center_frame h.gap (v.tuck t z s).bend
  have ho : Caller (-(v.tuck t z s).bend) v.M :=
    Caller.frame hf (by rw [add_neg_cancel];exact hh)
  have hm := neg_frame (h.frame hs)
  rw [←smul_neg] at hm
  have hc : Caller (v.speed z s • (-v.deformed t z s)) (v.stage t z s).M := by
    apply Caller.frame hm
    rw [←(h.pin hs).1,(v.tuck t z s).down (h.room hs).gain (h.room hs).speed]
    exact ho
  exact hc.smaller (h.room hs).speed
omit hs

theorem span (w : v.Fork t) : 0<v.window t z :=
  div_pos (half_pos (w.positive h.base)) (h.base.weight (h.base.left.trans h.edge.1))
theorem close_time (w : v.Fork t) :
    v.knob t z (v.window t z)=(v.stage t z (v.window t z)).seed := by
  have ht : v.window t z∈Icc 0 (v.window t z) := ⟨(h.span w).le,le_rfl⟩
  have he := h.time ht
  rw [sub_self,mul_zero,zero_mul] at he
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (h.room ht).speed.ne')).symm

theorem prime (w : v.Fork t) (hw : v.p*(w.l-1)<1) : (v.stage t z (v.window t z)).Prime := by
  let d := v.window t z
  let u := v.stage t z d
  have ht : d∈Icc 0 (v.window t z) := ⟨(h.span w).le,le_rfl⟩
  have hj : v.knob t z d=u.seed := h.close_time w
  have ha : u.Base := h.shape ht
  have hn : u.seed^2<u.width := hj ▸ h.narrow ht
  have he : u.seed<0 := hj ▸ w.damping h.base h.edge hw ht
  have hr : tr (u.F u.seed) (u.pole u.a)<0 := by rw [←hj];exact h.saddle ht w
  have ho : Caller (-u.F u.seed) u.M := by rw [←hj];exact h.calls ht (h.span w)
  have hh : Caller (u.ear u.seed) (1,0) := Caller.frame (ha.sec_pair hn) (by rw [ha.ear_base];exact ho)
  rw [ear,seed_shift,zero_sub] at hh
  let a := u.twin u.seed
  have hp : 0<a.β := mul_pos ha.step (sub_pos.mpr (he.trans (mul_pos ha.polar ha.left)))
  have hz : Chambers.delta (a.form 0)<0 :=
    (a.delta_eq (u.shiftTime u.seed-a.β) 0).trans_lt (ha.delta_neg hn)
  have hc : a.Responsive := ⟨ha.twin_rail hn,hz,hp,hh⟩
  exact ⟨ha,hn,he,hr,ha.focal.mp hc.strict⟩
end Bend
end Chambers.Flank.Well