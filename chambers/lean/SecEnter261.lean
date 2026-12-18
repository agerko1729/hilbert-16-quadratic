import WheelRobust261

/-! Inward crossing is a local condition on the velocity
of a moving point. The curve need not be a trajectory in
the coordinates of the guard. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f : Coeff} {K : Set Plane} {t : ℝ} {v : Plane} {x : ℝ → Plane}

theorem Face.mid_velocity (B : Face) (h : Rotor f) :
    act B.N (vel f B.e)=(B.growth f 1 0,B.angular f 1 0) := by
  rw [←B.speed,←B.mid,B.point_frame,Polar.polar (B.base h)]
  simp [Face.growth,Face.angular,Polar.rate,Polar.K,Polar.H]

theorem Guard.curve_enter (h : Guard f K) (hd : HasDerivAt x v t)
    (hm : x t ∈ rim K) (hv : 0<wedge (vel f (x t)) v) :
    ∀ᶠ u in 𝓝[<] t, x u ∉ closure (inner K) := by
  let B : Face := ⟨x t,h.nonzero hm.1⟩
  have hs : 0<spin f B.e := (h.moving hm).resolve_right (by intro he;simp [he,wedge] at hv)
  have hx : B.X (x t)=1 := B.x_mid
  have hy : B.Y (x t)=0 := by
    change (act B.N B.e).2=0
    rw [←B.mid,B.point_frame];simp
  have hu : B.u (x t)=0 := B.u_mid
  have ha : 0<B.angular f 1 0 := B.positive h.toRotor _ _ (by rw [B.mid];exact hs)
  have hd₁ : HasDerivAt (B.X ∘ x) (B.X v) t := (B.act_d hd).fst
  have hd₂ : HasDerivAt (B.Y ∘ x) (B.Y v) t := (B.act_d hd).snd
  have hd₃ : HasDerivAt (B.u ∘ x) (B.Y v) t := by
    apply (hd₂.div hd₁ (by simp [hx])).congr_deriv
    simp [hx,hy]
  have hrad : HasDerivAt (B.radius h) (B.growth f 1 0/B.angular f 1 0) ((B.u ∘ x) t) := by
    rw [comp_apply,hu]
    have he : 0<spin f (B.boundary h 0) := by rw [Face.boundary,B.starts h hm,B.mid];exact hs
    simpa [Face.slopeAt,B.starts h hm] using B.rim_d h he
  let gap := fun t => B.X (x t)-B.radius h (B.u (x t))
  have hg : gap t=0 := by simp [gap,hx,hu,B.starts h hm]
  have hneg : deriv gap t<0 := by
    have he : HasDerivAt gap (B.X v-B.growth f 1 0/B.angular f 1 0*B.Y v) t := hd₁.sub (hrad.comp t hd₃)
    rw [he.deriv,sub_neg,div_mul_eq_mul_div,lt_div_iff₀ ha]
    have hp := mul_pos B.posN hv
    change 0<determinant B.N*wedge (vel f B.e) v at hp
    rw [←act_wedge,B.mid_velocity h.toRotor] at hp
    unfold Face.X Face.Y wedge at *
    linarith only [hp]
  have he := eventually_nhdsWithin_sign_eq_of_deriv_neg hneg hg
  have hh := hd₁.continuousAt.eventually_const_lt (show 0<(B.X ∘ x) t by simp [hx])
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,hh.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with u he hh hu hc
  rw [sign_pos (sub_pos.mpr (show u<t from hu))] at he
  apply (sign_eq_one_iff.mp he).not_ge
  rcases h.closure_cases hc with hc|hc
  · exact sub_nonpos.mpr ((B.inside h hh).mp hc).le
  exact sub_nonpos.mpr ((B.is_rim h hh).mp hc).le

end Chambers.Wheel
