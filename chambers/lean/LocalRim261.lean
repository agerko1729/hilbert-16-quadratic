import WheelMulti261
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! A rotating arc supplies a smooth local radial boundary
even when other directions escape to infinity. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine

private theorem reverse_local {u v : ℝ → ℝ} (hd : ∀ᶠ t in 𝓝 0, HasDerivAt u (v t) t)
    (hc : ContinuousAt v 0) (hv : v 0 ≠ 0) :
    ∃ T : ℝ → ℝ, T (u 0) = 0 ∧ Tendsto T (𝓝 (u 0)) (𝓝 0) ∧
      ∀ᶠ s in 𝓝 (u 0), u (T s) = s ∧ HasDerivAt T (v (T s))⁻¹ s := by
  have h := (hasStrictDerivAt_of_hasDerivAt_of_continuousAt hd hc).hasStrictFDerivAt_equiv hv
  let e := h.toOpenPartialHomeomorph u
  let T := h.localInverse u _ _
  have hs := h.localInverse_tendsto
  have he : ∀ᶠ s in 𝓝 (u 0), s ∈ e.target := e.open_target.mem_nhds h.image_mem_toOpenPartialHomeomorph_target
  refine ⟨T,h.localInverse_apply_image,hs,?_⟩
  filter_upwards [he,hs.eventually hd,hs.eventually (hc.eventually_ne hv),
    eventually_eventually_nhds.mpr h.eventually_right_inverse] with s hs hd hv he
  exact ⟨he.self_of_nhds,HasDerivAt.of_local_left_inverse (e.continuousAt_symm hs) hd hv he⟩

namespace Face
variable (B : Face) {g : Coeff} {K : Set Plane}

def tangent (g : Coeff) (r x : ℝ) := x*B.growth g x r/B.angular g x r

def Piece (g : Coeff) (K : Set Plane) (R : ℝ → ℝ) (r : ℝ) :=
  0 < R r ∧ B.point r (R r) ∈ K ∧ 0 < B.angular g (R r) r ∧
    HasDerivAt R (B.tangent g r (R r)) r

theorem piece (hg : Rotor g) (hs : 0 < spin g B.e) (hK : localArc g K B.e) :
    ∃ R : ℝ → ℝ, R 0 = 1 ∧ ∀ᶠ r in 𝓝 0, B.Piece g K R r := by
  obtain ⟨z,hz,hw,h₀,hK⟩ := hK
  let u := B.u ∘ affine ∘ z
  let x := B.X ∘ affine ∘ z
  let v := fun t => (z t).2*B.angular g (x t) (u t)
  have he : B.point 0 1 = B.e := B.mid
  have hx : x 0 = 1 := by simp [x,h₀,←he,x_point]
  have hu : u 0 = 0 := by simp [u,h₀,←he,u_point]
  have ha : 0 < B.angular g 1 0 := B.positive hg _ _ (he.symm ▸ hs)
  have hv : 0 < v 0 := by unfold v; rw [hx,hu]; exact mul_pos hw ha
  have hpx : 0 < x 0 := by rw [hx]; norm_num
  obtain ⟨hx',hu'⟩ := B.rates hg hz hw hpx
  have cx : ContinuousAt x 0 := hx'.continuousAt
  have cu : ContinuousAt u 0 := hu'.continuousAt
  have cw := hz.cont.snd.continuousAt (x:=0)
  have cv : ContinuousAt v 0 := by
    unfold v angular Polar.rate Polar.K Polar.H Polar.A Polar.P Polar.B Polar.Q
    fun_prop
  have hp : ∀ᶠ t in 𝓝 0, 0 < x t ∧ 0 < v t :=
    (continuousAt_const.eventually_lt cx hpx).and (continuousAt_const.eventually_lt cv hv)
  have hd : ∀ᶠ t in 𝓝 0, HasDerivAt u (v t) t :=
    hp.mono fun t ht => (B.rates hg hz (hz.height_pos hw t) ht.1).2
  obtain ⟨T,hT,ht,he'⟩ := reverse_local hd cv hv.ne'
  rw [hu] at hT ht he'
  let R := x ∘ T
  refine ⟨R,by simp [R,hT,hx],?_⟩
  filter_upwards [he',ht.eventually hp] with r hr hp
  have hw' := hz.height_pos hw (T r)
  have hq : u (T r) = r := hr.1
  have he : B.point r (R r) = affine (z (T r)) := by
    calc B.point r (R r) = B.point (u (T r)) (x (T r)) := by rw [hq]; rfl
         _ = _ := (B.coords hp.1.ne').symm
  have ha : 0 < B.angular g (R r) r := by
    have h := pos_of_mul_pos_right hp.2 hw'.le
    change 0 < B.angular g (x (T r)) (u (T r)) at h
    rwa [hq] at h
  refine ⟨hp.1,he.symm ▸ hK _,ha,?_⟩
  have hh := (B.rates hg hz hw' hp.1).1.comp r hr.2
  apply hh.congr_deriv
  change (z (T r)).2*(x (T r)*B.growth g (x (T r)) (u (T r)))*(v (T r))⁻¹ = _
  unfold v tangent R
  simp only [comp_apply,hq]
  field_simp

end Face
end Chambers.Wheel
