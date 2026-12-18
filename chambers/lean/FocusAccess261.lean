import Split261
import DeformMode261
import FocusSlice261

/-! Algebraic access at a marked weak focus by varying only the
oscillator mode. The equilibrium and its derivative remain fixed. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Hopf
open FourCycles.Confinement (ZeroTrace)
open FourCycles.Focus.General (mode Quad D4 D4_formula D6 phase slice D4_slice D6_slice)
variable {f : Coeff} {p : Plane} {s : ℝ} {C : Quad}

def tilt (C : Quad) (t : ℝ) : Quad :=
  ⟨C.p,C.q-t*(C.p+C.r),C.r,C.u,C.v+t*(C.u+C.w),C.w⟩

theorem tilt_first (C : Quad) (t : ℝ) :
    8*D4 (tilt C t) = 8*D4 C - t*((C.p+C.r)^2 + (C.u+C.w)^2) := by
  rw [D4_formula,D4_formula]
  dsimp [tilt]
  ring

theorem cubic_access (hz : vel f p = 0) (ht : tr f p = 0) (hd : 0 < det f p)
    (hf : first f p = 0) (hs : s ≠ 0) (hm : mode (field f) p = C)
    (hn : C.p+C.r ≠ 0 ∨ C.u+C.w ≠ 0) : ∃ᶠ w in 𝓝 (f,p), Steps s 1 w := by
  let Q := fun t => tilt C (t*s)
  let g := fun t => deform f p (Q t)
  have hw : ZeroTrace (field f) p := zeroTrace ht hd
  have h₀ : Q 0 = mode (field f) p := by simp [Q,tilt,hm]
  have hl : Tendsto (fun t => (g t,p)) (𝓝[>] (0:ℝ)) (𝓝 (f,p)) := by
    apply deform_quad_limit f p hw h₀ <;> dsimp [Q,tilt] <;> fun_prop
  intro hb
  obtain ⟨t,hbad,hpos⟩ := ((hl.eventually hb).and self_mem_nhdsWithin).exists
  change 0 < t at hpos
  apply hbad
  have he : mode (field (g t)) p = Q t := deform_spec f p (Q t) hw
  have hform : first (g t) p*s = - (t*s^2*((C.p+C.r)^2+(C.u+C.w)^2)) := by
    unfold first
    rw [he,show Q t = tilt C (t*s) from rfl,tilt_first]
    unfold first at hf
    rw [hm] at hf
    rw [hf]
    ring
  apply steps_one ((replace_zero _ _ _).trans hz) ((replace_tr _ _ _).trans ht)
    ((replace_det _ _ _).symm ▸ hd)
  change first (g t) p * s < 0
  rw [hform,neg_neg_iff_pos]
  rcases hn with hh|hh <;> positivity

theorem quintic_steps_of_mode (hz : vel f p = 0) (ht : tr f p = 0) (hd : 0 < det f p)
    (hf : first f p = 0) (hq : 0 < second f p*s) (hm : mode (field f) p = C)
    (hn : C.p+C.r ≠ 0 ∨ C.u+C.w ≠ 0) : Steps s 2 (f,p) :=
  steps_two hz ht hd hf hq (cubic_access hz ht hd hf (right_ne_zero_of_mul hq.ne') hm hn)

theorem quintic_access {A B X Y : ℝ} (hz : vel f p = 0) (ht : tr f p = 0) (hd : 0 < det f p)
    (hs : s ≠ 0) (hm : mode (field f) p = slice A B X Y 5)
    (hn : phase A B X Y ≠ 0) : ∃ᶠ w in 𝓝 (f,p), Steps s 2 w := by
  let H := fun t => 5-t*phase A B X Y*s
  let Q := fun t => slice A B X Y (H t)
  let g := fun t => deform f p (Q t)
  have hw : ZeroTrace (field f) p := zeroTrace ht hd
  have h₀ : Q 0 = mode (field f) p := by simp [Q,H,hm]
  have hl : Tendsto (fun t => (g t,p)) (𝓝[>] (0:ℝ)) (𝓝 (f,p)) := by
    apply deform_quad_limit f p hw h₀ <;> dsimp [Q,H,slice] <;> fun_prop
  have hu : ∀ᶠ t in 𝓝 (0:ℝ), 0 < H t :=
    (show Continuous H by unfold H; fun_prop).continuousAt.eventually_const_lt (by norm_num [H])
  intro hb
  obtain ⟨t,⟨hbad,hH⟩,hpos⟩ :=
    (((hl.eventually hb).and (hu.filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
  change 0 < t at hpos
  apply hbad
  have he : mode (field (g t)) p = Q t := deform_spec f p (Q t) hw
  have hc : first (g t) p = 0 := by simp only [first,he,Q,D4_slice,mul_zero]
  have hq : 0 < second (g t) p*s := by
    have hv : second (g t) p*s = H t*t*(phase A B X Y)^2*s^2/192 := by
      rw [second,he,show Q t = slice A B X Y (H t) from rfl,D6_slice]
      unfold H
      ring
    rw [hv]
    positivity
  have hm' : (Q t).p + (Q t).r ≠ 0 ∨ (Q t).u + (Q t).w ≠ 0 := by
    by_contra! hh
    dsimp [Q,slice] at hh
    have hx : X = 0 := by linarith [hh.1]
    have hy : Y = 0 := by linarith [hh.2]
    simp [phase,hx,hy] at hn
  exact quintic_steps_of_mode ((replace_zero _ _ _).trans hz) ((replace_tr _ _ _).trans ht)
    ((replace_det _ _ _).symm ▸ hd) hc hq he hm'

end Chambers.Hopf
