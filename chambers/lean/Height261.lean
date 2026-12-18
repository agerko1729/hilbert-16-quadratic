import CompactCycles261
import Network261
import Barriers261

/-! Ordinates and ordinate velocity on a radial chart. At a critical
point of a nonconstant ordinate the slope must be nonzero. -/
open Filter Set Function
open scoped Topology
noncomputable section
namespace Chambers.Ridge
open FourCycles (Frame)

def H (B : Frame) (p : Space) := B.y (affine p)
def X (B : Frame) (p : Space) := B.x (affine p)
def R (B : Frame) (f : Coeff) (p : Space) := B.y (vel f (affine p))
def drive (B : Frame) (f : Coeff) (x y : ℝ) := B.y (vel f (B.point x y))
def slope (B : Frame) (f : Coeff) (y : ℝ) := drive B f 1 y - drive B f 0 y

variable {f : Coeff} {B : Frame} {z : ℝ → Space} {p : Space}

theorem affine_cont (hw : 0 < p.2) : ContinuousAt affine p := by
  unfold affine
  fun_prop (disch := positivity)

theorem H_cont (hw : 0 < p.2) : ContinuousAt (H B) p :=
  B.y_cont.continuousAt.comp (affine_cont hw)

theorem R_cont (hw : 0 < p.2) : ContinuousAt (R B f) p := by
  have hc : Continuous (vel f) := by unfold vel hom; fun_prop
  exact (B.y_cont.comp hc).continuousAt.comp (affine_cont hw)

theorem H_rate (h : Trajectory f z) (B : Frame) {t : ℝ} (hw : 0 < (z t).2) :
    HasDerivAt (H B ∘ z) ((z t).2 * R B f (z t)) t := by
  have hh := (h.affine_rate hw.ne').hasFDerivAt
  have h' := (hh.snd.hasDerivAt.const_mul B.v.1).sub (hh.fst.hasDerivAt.const_mul B.v.2)
  convert! h' using 1
  simp [R,Frame.y,FourCycles.wedge]
  ring

theorem X_rate (h : Trajectory f z) (B : Frame) {t : ℝ} (hw : 0 < (z t).2) :
    HasDerivAt (X B ∘ z) ((z t).2 * B.x (vel f (affine (z t)))) t := by
  have hh := (h.affine_rate hw.ne').hasFDerivAt
  have h' := (hh.fst.hasDerivAt.mul_const B.w.2).sub (hh.snd.hasDerivAt.mul_const B.w.1)
  convert! h' using 1
  simp [Frame.x,FourCycles.wedge]
  ring

theorem linear (hb : ang f B.v = 0) (x y : ℝ) :
    drive B f x y = drive B f 0 y + slope B f y * x := by
  have hx := B.normal (field f) x 0 y
  have hu := B.normal (field f) 1 0 y
  simp only [field_eval,field_T,hb,zero_mul,add_zero,sub_zero,mul_one] at hx hu
  unfold slope drive
  rw [hu]
  linarith

theorem formula (hb : ang f B.v = 0) (p : Space) :
    R B f p = drive B f 0 (H B p) + slope B f (H B p) * X B p := by
  rw [← linear hb]
  simp only [drive,H,X,Frame.point_xy,R]

def backward (B : Frame) (f : Coeff) (q : ℝ × ℝ) :=
  Lift.up (B.point ((q.2 - drive B f 0 q.1) / slope B f q.1) q.1)

theorem rewind (hb : ang f B.v = 0) (hp : p ∈ disk) (hw : 0 < p.2)
    (hs : slope B f (H B p) ≠ 0) : backward B f (H B p,R B f p) = p := by
  unfold backward
  rw [formula hb]
  simp only [add_sub_cancel_left,mul_div_cancel_left₀ _ hs]
  simp only [H,X,Frame.point_xy]
  exact Lift.up_affine hp hw

theorem backward_cont {q : ℝ × ℝ} (hs : slope B f q.1 ≠ 0) :
    ContinuousAt (backward B f) q := by
  have hd : Continuous (drive B f 0) := by unfold drive vel hom Frame.point Frame.y FourCycles.wedge; fun_prop
  have hc : Continuous (slope B f) := by unfold slope drive vel hom Frame.point Frame.y FourCycles.wedge; fun_prop
  have ht := Lift.continuous_up
  unfold backward Frame.point
  fun_prop

def factor (B : Frame) (f : Coeff) (x y u : ℝ) :=
  ((drive B f x 1 + drive B f x (-1) - 2*drive B f x 0)*(y+u)
    + drive B f x 1 - drive B f x (-1))/2

set_option maxHeartbeats 1200000 in
theorem diff (B : Frame) (f : Coeff) (x y u : ℝ) :
    drive B f x y - drive B f x u = factor B f x y u * (y-u) := by
  unfold factor drive vel hom Frame.point Frame.y FourCycles.wedge
  dsimp only
  ring

theorem regular_turn (hb : ang f B.v = 0) (hz : Trajectory f z)
    (hw : ∀ t, 0 < (z t).2) (hn : ∃ a b, H B (z a) ≠ H B (z b))
    {t : ℝ} (he : R B f (z t) = 0) : slope B f (H B (z t)) ≠ 0 := by
  intro hf
  let u := H B (z t)
  have hzero (x : ℝ) : drive B f x u = 0 := by
    rw [formula hb,hf,zero_mul,add_zero] at he
    rw [linear hb,hf,zero_mul,add_zero,he]
  let A s := (z s).2 * factor B f (X B (z s)) (H B (z s)) u
  have h₁ : Continuous (fun s => X B (z s)) :=
    continuous_iff_continuousAt.mpr fun s => (X_rate hz B (hw s)).continuousAt
  have h₂ : Continuous (fun s => H B (z s)) :=
    continuous_iff_continuousAt.mpr fun s => (H_rate hz B (hw s)).continuousAt
  have h₃ := hz.cont
  have hc : Continuous A := by unfold A factor drive vel hom Frame.point Frame.y FourCycles.wedge; fun_prop
  have hh (s : ℝ) : HasDerivAt (fun v => H B (z v) - u) (A s * (H B (z s) - u)) s := by
    have hd := diff B f (X B (z s)) (H B (z s)) u
    rw [hzero,sub_zero,linear hb,← formula hb] at hd
    rw [show A s * (H B (z s) - u) = (z s).2 * R B f (z s) by unfold A; rw [hd]; ring]
    exact (H_rate hz B (hw s)).sub_const u
  have ht (s : ℝ) : H B (z s) = u := by
    have hd := Barrier.linear_constant hc hh s t
    change _ * (H B (z s) - u) = _ * (u-u) at hd
    rw [sub_self,mul_zero] at hd
    exact sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left (Barrier.scale_pos A s).ne')
  obtain ⟨a,b,h⟩ := hn
  exact h ((ht a).trans (ht b).symm)

theorem simple_turn (hb : ang f B.v = 0) (hz : Trajectory f z)
    (hw : ∀ t, 0 < (z t).2) (hn : ∃ a b, H B (z a) ≠ H B (z b))
    {t : ℝ} (he : (R B f ∘ z) t = 0) : deriv (R B f ∘ z) t ≠ 0 := by
  change R B f (z t) = 0 at he
  have h := H_rate hz B (hw t)
  rw [he,mul_zero] at h
  have h₁ : Differentiable ℝ (drive B f 0) := by
    unfold drive vel hom Frame.point Frame.y FourCycles.wedge; fun_prop
  have h₂ : Differentiable ℝ (slope B f) := by
    unfold slope drive vel hom Frame.point Frame.y FourCycles.wedge; fun_prop
  have h₃ := (((h₁ _).hasDerivAt.comp t h).add (((h₂ _).hasDerivAt.comp t h).mul
    (X_rate hz B (hw t))))
  have h' : HasDerivAt (R B f ∘ z)
      (slope B f (H B (z t)) * ((z t).2 * B.x (vel f (affine (z t))))) t := by
    convert! h₃ using 1
    · exact funext fun v => formula hb (z v)
    · simp
  rw [h'.deriv]
  exact mul_ne_zero (regular_turn hb hz hw hn he) (mul_ne_zero (hw t).ne'
    (fun hx => hz.affine_moving (hw t).ne' (B.vanishes hx he)))

end Chambers.Ridge
