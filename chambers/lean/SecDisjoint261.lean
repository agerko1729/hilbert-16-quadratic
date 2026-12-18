import SecEnter261
import SecWindow261

/-! Under strict rotation an earlier orbit cannot cross
a later periodic orbit. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f g : Coeff} {K G : Set Plane} {t : ℝ} {v : Plane} {x : ℝ → Plane}

theorem Guard.curve_future (h : Guard f K) (hd : HasDerivAt x v t)
    (hm : x t ∈ rim K) (hv : 0<wedge (vel f (x t)) v) :
    ∀ᶠ u in 𝓝[>] t, x u ∈ inner K := by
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
    self_mem_nhdsWithin] with u he hh hu
  rw [sign_neg (sub_neg.mpr (show t<u from hu))] at he
  exact (B.inside h hh).mpr (sub_neg.mp (sign_eq_neg_one_iff.mp he))

theorem Guard.avoids_rim (h : Guard g K) (hr : Rotor f) (he : Enters f g K)
    (hp : (field f).PeriodicOrbit G) : Disjoint G (rim K) := by
  apply Set.disjoint_left.mpr
  intro p hp' hm
  obtain ⟨z,T,hz,hG⟩ := Lift.of_periodic hp
  obtain ⟨t,rfl⟩ := (lift_eq hG).symm.subset hp'
  have hw := hz.interior t
  have hh : 0<wedge (vel g (affine (z t))) ((z t).2 • vel f (affine (z t))) := by
    rw [wedge_scale₂];exact mul_pos hw (he _ hm)
  have hv := h.curve_future (hz.toTrajectory.affine_rate hw.ne') hm hh
  obtain ⟨u,hu,hv⟩ := (hv.and (nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_of_pos_right t hz.pos)))).exists
  have hj := h.run_enter hr hz.toTrajectory he (hz.interior u) hu hv.le
  rw [hz.periodic t] at hj
  exact inner_ne hj hm.1

end Chambers.Wheel
