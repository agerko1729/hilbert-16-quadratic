import SecUpFence261

/-! Restore a strict gap on the envelope by a common
small tilt. The angular form stays exactly fixed. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecPair.Up
open Chambers.Affine Wheel
variable {f : Coeff} {s t : ℝ}
def view (f : Coeff) (s t : ℝ) : Slice := (moved f s t, (Angle.x f,Angle.u f))
def lift (f : Coeff) (z : ℝ × ℝ) := view f (env f z.2+z.1*z.2) z.2

namespace Root
variable (h : Root f)
include h

theorem lead_eq (hs : axis f*t≤s) (ht : 0≤t) (hg : ∀ z,0<gap f s t (z,1)) :
    leadingTag (moved f s t)=0 := by
  obtain ⟨hi,hh⟩ := h.simple_gap hs ht hg
  let F:=moved f s t
  have he : zeros F={0,peg 1} := by
    ext p
    change vel F p=0 ↔ p=0 ∨ p=peg 1
    constructor
    · intro hp
      apply h.horizontal _ hp
      by_contra hn
      rw [pin_eq hn] at hp
      exact (hg _).ne' ((h.off hn).mp hp).2
    rintro (rfl|rfl)
    · exact (h.knots _ _).1
    exact (h.knots _ _).2
  have hk : Zeros.saddles F={peg 1} := by
    ext p
    change vel F p=0 ∧ Chambers.det F p<0 ↔ p=peg 1
    constructor
    · rintro ⟨hp,hd⟩
      exact (he.subset hp).resolve_left (by rintro rfl;exact hd.not_gt hh.2.1)
    rintro rfl
    exact ⟨(h.knots _ _).2,hh.2.2 _ (h.knots _ _).2 (by simp [peg])⟩
  have hv := (Zeros.index_sum hi hh.simple).2
  change _=leadingTag F at hv
  rw [he,hk,ncard_pair (Ne.symm (by simp [peg])),ncard_singleton] at hv
  change leadingTag F=0
  omega

theorem saddle (s t : ℝ) : tr (moved f s t) (peg 1)=t := by
  have he := h.zero
  simp [tr,peg,moved] at he ⊢
  linarith only [he]

omit h in
theorem turn_rate (s t : ℝ) : (view f s t).slope=Angle.K f+s-Angle.x f/2*t := by
  simp [view,Angle.K,Angle.view,Slice.slope,Slice.f,Slice.x,Slice.u,Gauge.pace,moved,peg,jac]
  ring

omit h in
theorem start_rate (s t : ℝ) : (view f s t).rate=(Angle.view f).rate := by
  simp [Slice.rate,view,Angle.view,Slice.f,Slice.x,Slice.u,Gauge.pace,moved,jac]

theorem forward (hs : axis f*t≤s) (ht : 0≤t) : 0<(view f s t).slope := by
  rw [turn_rate]
  linarith only [hs,h.growing,mul_le_mul_of_nonneg_right h.axis_high.le ht]

theorem view_valid (hs : axis f*t≤s) (ht : 0≤t) (hm : 2*t≤tr f 0) (hg : ∀ z,0<gap f s t (z,1)) :
    (view f s t).Valid := by
  obtain ⟨hi,hh⟩ := h.simple_gap hs ht hg
  have hu := h.toResonant.slice h.regular
  have he : fits (moved f s t) (Gauge.L (Angle.x f) (Angle.u f) 1) := by
    obtain ⟨a,b,hb⟩ := hu.fits
    exact ⟨a,b,fun p => (ang_eq f s t p).trans (hb p)⟩
  have hw : 0≤tr (moved f s t) 0 := by rw [mark];linarith only [hm]
  have hp : 0<(jac (moved f s t) 0).1.2 := by simpa [jac,moved] using h.up
  exact ⟨hh,(h.knots _ _).2,hu.hd,he,hi,h.lead_eq hs ht hg,hw,(h.sharpAt s t).le,hp⟩

theorem cont_lift : Continuous (lift f) := by
  have hs : Continuous (fun z : ℝ × ℝ => (env f z.2+z.1*z.2,z.2)) := by
    have hc:=h.continuous_env;fun_prop
  exact ((move_cont f).comp hs).prodMk continuous_const

theorem at_start (r : ℝ) : lift f (r,0)=Angle.view f := by simp [lift,view,h.zero_env,start,Angle.view]

theorem valid_lift {r : ℝ} (hr : 0<r) (ht : 0≤t) (hm : 2*t≤tr f 0) : (lift f (r,t)).Valid := by
  rcases ht.eq_or_lt with rfl|ht
  · rw [h.at_start];exact h.toResonant.slice h.regular
  have hu := lt_add_of_pos_right (env f t) (mul_pos hr ht)
  exact h.view_valid ((h.high t).trans hu.le) ht.le hm (h.strict hu)

theorem uniform (hf : Holds f) (ht : 2*t<tr f 0) :
    ∀ᶠ r in 𝓝 (0:ℝ),∀ u∈Icc 0 t,Holds (lift f (r,u)).f := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro u hu
  have he := h.survives hf hu.1 (by linarith only [ht,hu.2])
  have hc : Tendsto (fun z : ℝ × ℝ => (lift f z).f) (𝓝 (0,u)) (𝓝 (W f u)) := by
    simpa only [lift,view,W,zero_mul,add_zero,Slice.f] using h.cont_lift.fst.tendsto (0,u)
  filter_upwards [hc.eventually (he.near (h.rotor ..))] with v hv
  exact hv (h.knots _ _).1

end Root
end Chambers.SecPair.Up
