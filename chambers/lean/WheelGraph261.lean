import WheelFace261
import WheelRim261
import WheelContact261

/-! The graph of the first radial crossing. Its derivative is
determined by any supporting trajectory through a regular point. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f : Coeff} {K : Set Plane} {p : Plane} {r x : ℝ}

namespace Face
variable (B : Face)

theorem scale (r x y : ℝ) : B.point r (x*y) = x • B.point r y := by rw [point,point,smul_smul]
theorem ratio_eq {y : ℝ} (hy : y ≠ 0) : B.point r x = (x/y) • B.point r y := by
  rw [←B.scale,div_mul_cancel₀ _ hy]

def radius (h : Guard f K) (r : ℝ) : ℝ := (h.point (B.dir_ne r)).choose
def boundary (h : Guard f K) (r : ℝ) := B.point r (B.radius h r)

variable (h : Guard f K)
include h

theorem pos (r : ℝ) : 0 < B.radius h r := (h.point (B.dir_ne r)).choose_spec.1
theorem mem (r : ℝ) : B.boundary h r ∈ rim K := (h.point (B.dir_ne r)).choose_spec.2

theorem lower (hx : 0 < x) (hp : B.point r x ∈ K) : B.radius h r ≤ x := by
  have hm : (B.radius h r/x) • B.point r x ∈ rim K := by rw [←B.ratio_eq hx.ne']; exact B.mem h _
  exact (div_le_one hx).mp (rim_le hp hm)

theorem char_rim (hx : 0 < x) : B.point r x ∈ rim K ↔ x = B.radius h r := by
  constructor
  · intro hp
    rw [B.ratio_eq (B.pos h r).ne'] at hp
    exact (div_eq_one_iff_eq (B.pos h r).ne').mp (rim_eq (B.mem h r) hp (div_pos hx (B.pos h _)))
  · rintro rfl; exact B.mem h r

theorem char_inner (hx : 0 < x) : B.point r x ∈ inner K ↔ x < B.radius h r := by
  rw [B.ratio_eq (B.pos h r).ne']
  exact ⟨fun hp => (div_lt_one (B.pos h r)).mp (inner_lt (B.mem h r).1 hp),
    fun hp => rim_inner (B.mem h r) ⟨(div_pos hx (B.pos h r)).le,(div_lt_one (B.pos h r)).mpr hp⟩⟩

theorem is_rim (hx : 0 < B.X p) : p ∈ rim K ↔ B.X p = B.radius h (B.u p) := by
  have hh := B.char_rim h (r:=B.u p) hx
  rwa [←B.coords hx.ne'] at hh

theorem inside (hx : 0 < B.X p) : p ∈ inner K ↔ B.X p < B.radius h (B.u p) := by
  have hh := B.char_inner h (r:=B.u p) hx
  rwa [←B.coords hx.ne'] at hh

theorem side (hx : 0 < B.X p) (hp : p ∈ K) : B.radius h (B.u p) ≤ B.X p :=
  B.lower h hx (by rwa [←B.coords hx.ne'])

theorem starts (hp : B.e ∈ rim K) : B.radius h 0 = 1 :=
  ((B.char_rim h (r:=0) zero_lt_one).mp (by rwa [B.mid])).symm

theorem continuous_radius : Continuous (B.radius h) := by
  apply continuous_iff_continuousAt.mpr
  intro r A hA
  have hc : Continuous (fun w : ℝ × Plane => B.point w.1 (B.X w.2)) := by
    exact (B.cont_x.comp continuous_snd).smul (B.cont_dir.comp continuous_fst)
  have he : ∀ᶠ t in 𝓝 r, ∀ p ∈ rim K, 0 ≤ B.X p → p = B.point t (B.X p) → B.X p ∈ A := by
    apply h.compact_rim.eventually_forall_of_forall_eventually
    intro p hp
    by_cases ha : B.X p < 0
    · filter_upwards [(B.cont_x.comp continuous_snd).continuousAt.eventually_lt
        (x₀:=(r,p)) continuousAt_const ha] with w hw hz
      exact (hw.not_ge hz).elim
    by_cases hb : p = B.point r (B.X p)
    · have hx : 0 < B.X p := by
        apply lt_of_le_of_ne (le_of_not_gt ha)
        intro heq
        rw [←heq,point,zero_smul] at hb
        exact h.nonzero hp.1 hb
      have he := (B.char_rim h hx).mp (hb ▸ hp)
      have hs : A ∈ 𝓝 (B.X p) := he.symm ▸ hA
      filter_upwards [((B.cont_x.comp continuous_snd).continuousAt (x:=(r,p))).preimage_mem_nhds hs]
        with w hw _ _
      exact hw
    · filter_upwards [(isOpen_ne_fun continuous_snd hc).mem_nhds (x:=(r,p)) hb] with w hw _ hg
      exact (hw hg).elim
  change ∀ᶠ t in 𝓝 r, B.radius h t ∈ A
  filter_upwards [he] with t ht
  have he' : B.X (B.boundary h t) = B.radius h t := B.x_point _ _
  rw [←he']
  exact ht _ (B.mem h t) (by rw [he']; exact (B.pos h t).le) (by rw [he']; rfl)

theorem continuous_boundary : Continuous (B.boundary h) :=
  (B.continuous_radius h).smul B.cont_dir

def slopeAt (r : ℝ) := B.radius h r * B.growth f (B.radius h r) r / B.angular f (B.radius h r) r

theorem slope_cont (hr : 0 < spin f (B.boundary h r)) : ContinuousAt (B.slopeAt h) r := by
  have hn : B.angular f (B.radius h r) r ≠ 0 := (B.positive h.toRotor _ _ hr).ne'
  have hc := B.continuous_radius h
  unfold slopeAt growth angular Polar.A Polar.P Polar.rate Polar.K Polar.H Polar.A Polar.P Polar.B Polar.Q
  fun_prop (disch := exact hn)

theorem touches (hr : 0 < spin f (B.boundary h r)) : contact (B.radius h) (B.slopeAt h) r := by
  obtain ⟨z,hz,hw,h₀,hk⟩ := h.through _ (B.mem h r).1 (spin_move hr)
  let u := B.u ∘ affine ∘ z
  let x := B.X ∘ affine ∘ z
  have hx : x 0 = B.radius h r := by simp [x,h₀,boundary,x_point]
  have hu : u 0 = r := by simp [u,h₀,boundary,u_point _ (B.pos h r).ne']
  have hp : 0 < x 0 := hx.symm ▸ B.pos h r
  have hv : 0 < B.angular f (B.radius h r) r := B.positive h.toRotor _ _ hr
  obtain ⟨hx',hu'⟩ := B.rates h.toRotor hz hw hp
  change HasDerivAt x ((z 0).2*(x 0*B.growth f (x 0) (u 0))) 0 at hx'
  change HasDerivAt u ((z 0).2*B.angular f (x 0) (u 0)) 0 at hu'
  rw [hx,hu] at hx' hu'
  refine ⟨u,x,_,mul_pos hw hv,hu,hx,hu',hx'.congr_deriv ?_,?_⟩
  · unfold slopeAt; field_simp
  · filter_upwards [continuousAt_const.eventually_lt hx'.continuousAt hp] with t ht
    exact B.side h ht (hk t)

theorem rim_d (hr : 0 < spin f (B.boundary h r)) : HasDerivAt (B.radius h) (B.slopeAt h r) r := by
  apply contact.derivative (B.continuous_radius h) (B.slope_cont h hr)
  filter_upwards [continuousAt_const.eventually_lt
    ((spin_cont f).comp (B.continuous_boundary h)).continuousAt hr] with t ht
  exact B.touches h ht

end Face
end Chambers.Wheel
