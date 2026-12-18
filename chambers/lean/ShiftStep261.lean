import RailShift261
import ShiftShell261

/-! Radial push on a saddle rail, including the potential
moving vertex. -/
open Set
noncomputable section
namespace Chambers.Wheel.Rail
open Chambers.Affine
variable {f g : Coeff} {K : Set Plane} {p : Plane} {t : ℝ}
    (r : Rail g) (h : Guard g K)
    (hs : ∀ p ∈ rim K, vel g p = 0 → det g p < 0)
include r
theorem forward (he : Shift g f t) :
    wedge (vel f p) (vel g p)=t*r.c*p.2^2*r.L p := by
  rw [he];simp [wedge,r.field,L,S];ring
theorem backward (he : Shift f g t) :
    wedge (vel g p) (vel f p)=t*r.c*p.2^2*r.L p := by
  rw [show vel f p=vel g p-(0,t*p.2) from eq_sub_of_add_eq (he _).symm]
  simp [wedge,r.field,L,S];ring

include h hs
theorem moving_pos (hp : p ∈ closure (inner K)) (hv : vel g p ≠ 0) : 0 < r.L p := by
  rcases h.closure_cases hp with hp|hp
  · exact r.positive h hs hp
  exact lt_of_le_of_ne (r.nonneg h hs hp) (fun he => hv (r.contact h hs hp he.symm))

theorem exits_on (ht : 0 ≤ t) (he : Shift g f t) : PartialTurn g f K := by
  intro p hp
  rw [r.forward he]
  apply mul_nonneg (mul_nonneg (mul_nonneg ht r.scale.le) (sq_nonneg p.2))
  rcases h.closure_cases hp with hp|hp
  · exact (r.positive h hs hp).le
  exact r.nonneg h hs hp

theorem enters_off (ht : 0 < t) (he : Shift f g t) (hr : RegularRim g K)
    (hp : p ∈ rim K) (hy : p.2 ≠ 0) : 0 < wedge (vel g p) (vel f p) := by
  rw [r.backward he]
  exact mul_pos (mul_pos (mul_pos ht r.scale) (sq_pos_of_ne_zero hy))
    (r.moving_pos h hs (Guard.rim_closure hp) (hr _ hp))

theorem radial_push (ht : 0 < t) (he : Shift g f t)
    (hy : ∀ p : Plane, vel g p = 0 → p.2 = 0 → 0 ≤ det g p) : RadialPush f K := by
  intro p hp hn a ha
  by_cases hv : vel g p=0
  · have h₁ := (h.closure_cases hp).resolve_left (fun hu => spin_move (h.positive hu hn) hv)
    have h₂ : p.2 ≠ 0 := fun he => (hs _ h₁ hv).not_ge (hy _ hv he)
    rw [he,hv,zero_add] at ha
    have hh : t*p.2=a*p.2 := congrArg Prod.snd ha
    exact (mul_right_cancel₀ h₂ hh) ▸ ht
  have h₁ : 0 < spin g p := by
    rcases h.closure_cases hp with hu|hu
    · exact h.positive hu hn
    exact (h.moving hu).resolve_right hv
  have h₂ : p.2 ≠ 0 := by
    intro he'
    rw [he,he',mul_zero,show ((0,0):Plane)=0 from rfl,add_zero] at ha
    rw [spin,ha,wedge_scale₂,wedge_fixed,mul_zero] at h₁
    exact lt_irrefl _ h₁
  have h₃ : 0 < wedge (vel f p) (vel g p) := by
    rw [r.forward he]
    exact mul_pos (mul_pos (mul_pos ht r.scale) (sq_pos_of_ne_zero h₂)) (r.moving_pos h hs hp hv)
  rw [ha,wedge_scale₁] at h₃
  exact pos_of_mul_pos_left h₃ h₁.le
end Chambers.Wheel.Rail
