import Elevation261
import WheelGraph261

/-! Unimodal radial graphs for bounded angular circuits with
affine-in-abscissa normal velocity. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
namespace Face
variable (B : Face) {f : Coeff} {K : Set Plane} (h : Guard f K)

theorem cont_y : Continuous B.Y := by unfold Y act;fun_prop

theorem magnitudes : ∃ C>0, ∀ r, |r| * B.radius h r < C := by
  obtain ⟨c,hc⟩ := (h.compact_rim.image B.cont_y.abs).bddAbove
  refine ⟨|c|+1,by positivity,fun r => ?_⟩
  have hh := hc (mem_image_of_mem _ (B.mem h r))
  change |B.Y (B.boundary h r)| ≤ c at hh
  rw [Y,boundary,B.point_frame,abs_mul,abs_of_pos (B.pos h r),mul_comm] at hh
  exact hh.trans_lt ((le_abs_self c).trans_lt (lt_add_one _))

theorem tiny {v : ℝ} (hv : 0<v) (t : ℝ) :
    ∃ r<t, ∃ s>t, B.radius h r<v ∧ B.radius h s<v := by
  obtain ⟨C,hC,hv'⟩ := B.magnitudes h
  let s := C/v+|t|+1
  have hp : |t|<s := by unfold s; linarith [div_pos hC hv]
  have hs : 0<s := (abs_nonneg _).trans_lt hp
  have hle : C≤s*v := (div_le_iff₀ hv).mp (by unfold s;linarith [abs_nonneg t])
  have hg (r) (hr : |r|=s) : B.radius h r<v := by
    have hw := hv' r
    rw [hr] at hw
    exact lt_of_mul_lt_mul_left (hw.trans_le hle) hs.le
  exact ⟨-s,(abs_lt.mp hp).1,s,(abs_lt.mp hp).2,hg _ (by simp [abs_of_pos hs]),hg _ (abs_of_pos hs)⟩

theorem peak : ∃ b, ∀ r, B.radius h r ≤ B.radius h b := by
  obtain ⟨p,hp,hm⟩ := h.compact_rim.exists_isMaxOn ⟨_,B.mem h 0⟩ B.cont_x.continuousOn
  have ha (r) : B.radius h r ≤ B.X p := by simpa [boundary,B.x_point] using hm (B.mem h r)
  rw [(B.is_rim h ((B.pos h 0).trans_le (ha 0))).mp hp] at ha
  exact ⟨_,ha⟩

theorem rim_rate {r : ℝ} (hr : vel f (B.boundary h r) ≠ 0) :
    ∃ k>0, HasDerivAt (B.radius h) (k*B.X (vel f (B.boundary h r))) r := by
  have hu := (h.moving (B.mem h r)).resolve_right hr
  have hg : B.X (vel f (B.boundary h r))=B.radius h r*B.growth f (B.radius h r) r := by
    rw [X,←B.speed,boundary,B.point_frame,Polar.polar (B.base h.toRotor)]
    rfl
  have ha := B.positive h.toRotor _ _ hu
  refine ⟨_,inv_pos.mpr ha,?_⟩
  rw [hg,inv_mul_eq_div]
  exact B.rim_d h hu

structure Vertical (f : Coeff) (A w d : ℝ) : Prop where
  pos : 0<A
  tilt : w<0
  rate : ∀ p, B.X (vel f p) = w*B.X p-(A+d*B.X p)*B.Y p

variable {B} {A w d : ℝ}
theorem Vertical.normal (hv : B.Vertical f A w d) (r : ℝ) :
    B.X (vel f (B.boundary h r)) = B.radius h r*(w-(A+d*B.radius h r)*r) := by
  rw [hv.rate,boundary,B.x_point,Y,B.point_frame]
  ring

theorem Vertical.elevation (hv : B.Vertical f A w d) : Elevation (B.radius h) A w d := by
  refine ⟨B.continuous_radius h,B.pos h,hv.pos,hv.tilt,?_,?_⟩
  · intro c hc t
    obtain ⟨r,hr,_,_,ha,_⟩ := B.tiny h hc t
    exact ⟨r,hr,ha⟩
  intro t hn
  have hh := hv.normal h t
  have hr : vel f (B.boundary h t)≠0 := by
    intro he
    rw [he,X,act_zero] at hh
    exact mul_ne_zero (B.pos h t).ne' hn hh.symm
  obtain ⟨k,hk,he⟩ := B.rim_rate h hr
  rw [hh,←mul_assoc] at he
  exact ⟨_,mul_pos hk (B.pos h t),he⟩

end Face
end Chambers.Wheel
