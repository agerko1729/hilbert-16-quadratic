import SctTransportGap261

/-! An outward comparison through an angle change.
    Stationary guard vertices require strictly outward
    radial speed. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine Lift
variable {f g : Coeff} {K : Set Plane} {t : ℝ} {v : Plane} {x : ℝ → Plane}

theorem Guard.curve_exit (h : Guard f K) (hd : HasDerivAt x v t)
    (hm : x t ∈ rim K) (hv : 0<wedge v (vel f (x t))) :
    ∀ᶠ u in 𝓝[>] t, x u ∉ closure (inner K) := by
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
  have hneg : 0<deriv gap t := by
    have he : HasDerivAt gap (B.X v-B.growth f 1 0/B.angular f 1 0*B.Y v) t := hd₁.sub (hrad.comp t hd₃)
    rw [he.deriv,sub_pos,div_mul_eq_mul_div,div_lt_iff₀ ha]
    have hp := mul_pos B.posN hv
    change 0<determinant B.N*wedge v (vel f B.e) at hp
    rw [←act_wedge,B.mid_velocity h.toRotor] at hp
    unfold Face.X Face.Y wedge at *
    linarith only [hp]
  have he := Ridge.rising hg hneg
  have hh := hd₁.continuousAt.eventually_const_lt (show 0<(B.X ∘ x) t by simp [hx])
  filter_upwards [he,hh.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with u he hh hu hc
  apply he.not_ge
  rcases h.closure_cases hc with hc|hc
  · exact sub_nonpos.mpr ((B.inside h hh).mp hc).le
  exact sub_nonpos.mpr ((B.is_rim h hh).mp hc).le

theorem Guard.curve_knot (h : Guard f K) (hm : x t∈rim K)
    (hz : vel f (x t)=0) {d : ℝ} (hv : 0<d) (hd : HasDerivAt x (d • x t) t) :
    ∀ᶠ u in 𝓝[>] t,x u∉closure (inner K) := by
  have hs : spin f (x t)=0 := by simp [spin,hz,wedge]
  have hc : Differentiable ℝ (spin f) := by unfold spin vel hom wedge;fun_prop
  have ht := (hc _).hasFDerivAt.comp_hasDerivAt t hd
  rw [h.toRotor.spin_turn _ _ hs] at ht
  have hneg : deriv (fun u => spin f (x u)) t < 0 :=
    ht.deriv.trans_lt (neg_neg_of_pos (mul_pos hv (h.rot _ (h.nonzero hm.1))))
  filter_upwards [(eventually_nhdsWithin_sign_eq_of_deriv_neg hneg hs).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with u ha hh hx
  rw [sign_neg (sub_neg.mpr (show t<u from hh))] at ha
  exact (sign_eq_neg_one_iff.mp ha).not_ge (h.closed_spin hx)

namespace AngleMap
variable (L : AngleMap)
def exits (f g : Coeff) (K : Set Plane) := ∀ p∈L.boundary K,
  0<wedge (fderiv ℝ L.R p (vel f p)) (vel g (L.R p)) ∨
  vel g (L.R p)=0 ∧ ∃ d> (0:ℝ), vel f p=d • p
def pushes (f : Coeff) (K : Set Plane) := ∀ p∈L.disk K,p≠0 → ∀ s : ℝ,vel f p=s • p → 0<s
variable {L} {p : Plane} {z : ℝ → Space}

theorem exits.run (he : L.exits f g K) (h : Guard g K) (hz : Trajectory f z)
    (hw : 0<(z 0).2) (ha : L.R (affine (z 0))∈inner K) (ht : t≤0) :
    L.R (affine (z t))∈inner K := by
  apply no_entry (inner_open h.finiteSize.isClosed) (L.contR.comp (affine_cont hz hw)) _ ha ht
  intro u hc hn
  have hp := (h.closure_cases hc).resolve_left hn
  have hw := hz.height_pos hw u
  have hi:=L.boundary_ne h hp
  have hd := ((L.smooth _ hi).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt u
    (hz.affine_rate hw.ne')
  rcases he _ hp with he|⟨hm,d,hv,he⟩
  · apply h.curve_exit hd hp
    rw [map_smul,wedge_scale₁]
    exact mul_pos hw he
  simp only [comp_apply] at he hd hi
  rw [he,smul_smul,map_smul,L.linear _ hi] at hd
  exact h.curve_knot hp hm (mul_pos hw hv) hd

theorem pushes.sole (hp : L.pushes f K) (hh : p∈L.disk K) (hv : vel f p=0) : p=0 := by
  by_contra hn;exact lt_irrefl _ (hp _ hh hn 0 (by simp [hv]))
theorem pushes.speed (hp : L.pushes f K) (hr : Rotor f) (hz : Trajectory f z)
    (hw : 0 < (z 0).2) (ha : 0 < spin f (affine (z 0)))
    (hm : ∀ t ≤ 0, affine (z t) ∈ L.disk K) (ht : t ≤ 0) :
    0 < spin f (affine (z t)) := by
  rcases ht.eq_or_lt with rfl|ht
  · exact ha
  by_contra! hn
  have hh : 0 < -spin f (affine (z 0)) := by
    apply FourCycles.Excursion.upcross (f:=fun t => -spin f (affine (z t))) ht
      (fun u _ => (spin_diff hz hw u).neg) _ (neg_nonneg.mpr hn)
    intro u hu he
    have he := neg_eq_zero.mp he
    have hw := hz.height_pos hw u
    have hn : affine (z u) ≠ 0 := fun he => hz.affine_moving hw.ne' (he.symm ▸ hr.base)
    obtain ⟨r,hv⟩ := Equator.proportional hn he
    change 0 < deriv (-(fun t => spin f (affine (z t)))) u
    rw [(spin_d hr hz hw he hv).neg.deriv,neg_neg]
    exact mul_pos (mul_pos hw (hp _ (hm _ hu.2) hn r hv)) (hr.rot _ hn)
  exact (neg_neg_of_pos ha).not_gt hh

end AngleMap
end Chambers.Wheel
