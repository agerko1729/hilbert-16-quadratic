import WheelOmega261
import Collar261

/-! A trajectory beginning close to a source and inside a guard
is bounded for all forward time and stays away from the source. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine Lift Limit
variable {f g : Coeff} {K : Set Plane} {z : ℝ → Space} {q : Plane}

open Collar in
theorem repels (hd : 0 < det f 0) (ht : 0 < tr f 0) (hv : vel f 0 = 0)
    (hn : q ≠ 0) (hr : energy f 0 q ≤ radius f 0) : 0 < metric f 0 q (vel f q) := by
  have hs := sq_pos hn
  have h₁ := (lower f 0 q).trans hr
  have h₂ := (le_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one (c_nonneg f 0))).mp h₁
  have h₃ : C f 0 * Affine.sq q < (tr f 0*det f 0)^2 := by
    apply (mul_lt_mul_iff_right₀ hd).mp
    nlinarith only [h₂,mul_pos hd hs]
  have h₄ := mul_lt_mul_of_pos_right h₃ (sq_pos_of_pos hs)
  have he : vel f q = act (jac f 0) q + hom f q 0 := by simpa [hv] using expansion f 0 q
  have hl : metric f 0 q (act (jac f 0) q) = tr f 0 * det f 0 * Affine.sq q := by
    simpa [metric,trace_jac,determinant_jac] using linear (jac f 0) q
  rw [he,add_right,hl]
  have hp : 0 < tr f 0 * det f 0 * Affine.sq q := mul_pos (mul_pos ht hd) hs
  by_contra! hj
  have hk : tr f 0 * det f 0 * Affine.sq q ≤ -(metric f 0 q (hom f q 0)) := by linarith only [hj]
  nlinarith only [h₄,estimate f 0 q,pow_le_pow_left₀ hp.le hk 2]

theorem energy_floor (hs : vel f 0 = 0 ∧ 0 < det f 0 ∧ 0 < tr f 0) (hz : Trajectory f z) (hw : 0 < (z 0).2) :
    ∃ d > 0, ∀ t ≥ (0:ℝ), d ≤ Collar.energy f 0 (affine (z t)) := by
  have h₀ (t : ℝ) : affine (z t) ≠ 0 :=
    fun he => hz.affine_moving (hz.height_pos hw t).ne' (he.symm ▸ hs.1)
  have hpos := (mul_pos hs.2.1 (sq_pos (h₀ 0))).trans_le (Collar.lower f 0 _)
  let d := min (Collar.radius f 0) (Collar.energy f 0 (affine (z 0)))
  let v := fun t => Collar.energy f 0 (affine (z t)) - d
  have hd (t) : HasDerivAt v (2*(z t).2*Collar.metric f 0 (affine (z t)) (vel f (affine (z t)))) t := by
    simpa only [comp_apply,sub_zero] using
      (Collar.energy_rate (p:=0) (hz.affine_rate (hz.height_pos hw t).ne')).sub_const d
  refine ⟨d,lt_min (Collar.radius_pos hs.2.1 hs.2.2.ne') hpos,?_⟩
  intro t ht
  rcases ht.eq_or_lt with rfl|ht
  · exact min_le_right _ _
  apply le_of_lt
  apply sub_pos.mp
  apply FourCycles.Excursion.upcross (f:=v) ht (fun t _ => (hd t).differentiableAt) _
    (sub_nonneg.mpr (min_le_right _ _))
  intro u _ hu
  rw [(hd u).deriv]
  have he := (sub_eq_zero.mp hu).trans_le (min_le_left _ _)
  exact mul_pos (mul_pos two_pos (hz.height_pos hw _)) (repels hs.2.1 hs.2.2 hs.1 (h₀ _) he)

theorem Guard.launch (h : Guard g K) (hf : Rotor f) :
    ∃ z, Trajectory f z ∧ 0 < (z 0).2 ∧ affine (z 0) ∈ inner K ∧ 0 < spin f (affine (z 0)) := by
  obtain ⟨v,hv,ha⟩ := has_root f
  obtain ⟨s,hs,hk⟩ := h.point hv
  let p := (1/2:ℝ) • (s • v)
  have hj : p ∈ inner K := rim_inner hk (by norm_num)
  have hp : 0 < spin f p := by
    unfold p
    rw [smul_smul,hf.scale,ha,mul_zero,add_zero]
    exact mul_pos (sq_pos_of_pos (by positivity)) (hf.rot _ hv)
  obtain ⟨z,hz,hz'⟩ := Solution.complete f (up_disk p)
  have hw : 0 < (z 0).2 := by rw [hz]; exact up_pos _
  have he : affine (z 0) = p := by rw [hz,affine_up]
  have hm : compact f (z 0) ≠ 0 := by
    intro ht
    have hv := (finite_zero hw.ne' ht).2
    rw [he] at hv
    exact spin_move hp hv
  exact ⟨z,hz'.trajectory hm,hw,he.symm ▸ hj,he.symm ▸ hp⟩

theorem Guard.winds (h : Guard g K) (hf : Rotor f) (hs : vel f 0 = 0 ∧ 0 < det f 0 ∧ 0 < tr f 0)
    (hin : Inward f g) (he : zeros g ⊆ zeros f) :
    ∃ z, Winding f z ∧ shadow z ⊆ closure (inner K) ∧
      ∀ᶠ t in atTop, affine (z t) ∈ inner K ∧ 0 < spin f (affine (z t)) := by
  obtain ⟨z,hz,hw,hp,hrot⟩ := h.launch hf
  obtain ⟨d,hd,hE⟩ := energy_floor hs hz hw
  let S := closure (inner K) ∩ {p | 0 ≤ spin f p} ∩ {p | d ≤ Collar.energy f 0 p}
  have hc : Continuous (Collar.energy f 0) := by
    unfold Collar.energy Collar.metric Collar.dot act; fun_prop
  have hS : IsCompact S := (h.compact_inner.inter_right (isClosed_le continuous_const
    (spin_cont f))).inter_right (isClosed_le continuous_const hc)
  have ht (t : ℝ) (ht : 0 ≤ t) : affine (z t) ∈ inner K ∧ 0 < spin f (affine (z t)) :=
    ⟨h.trap hf hin he hz hw hp ht,h.rotates hf hin he hz hw hp hrot ht⟩
  have hi : omega z ⊆ up '' S := by
    apply omega_sub (hS.image continuous_up).isClosed
    filter_upwards [eventually_ge_atTop 0] with t ht'
    exact ⟨_,⟨⟨subset_closure (ht t ht').1,(ht t ht').2.le⟩,hE t ht'⟩,
      up_affine (hz.mem t) (hz.height_pos hw t)⟩
  have hu : shadow z ⊆ S := by
    rintro _ ⟨q,hq,rfl⟩
    obtain ⟨_,hm,rfl⟩ := hi hq
    simpa using hm
  have h₀ : (0:Plane) ∉ shadow z := by
    intro he
    have ht : d ≤ Collar.energy f 0 0 := (hu he).2
    simp [Collar.energy,Collar.metric,Collar.dot,act_zero] at ht
    exact hd.not_ge ht
  have hg : ∀ p ∈ omega z, 0 < p.2 := by
    intro p hp
    obtain ⟨q,_,rfl⟩ := hi hp
    exact up_pos _
  exact ⟨z,⟨hf,hz,hw,hg,h₀,fun _ h => (hu h).1.2⟩,fun _ h => (hu h).1.1,
    (eventually_ge_atTop 0).mono ht⟩

end Chambers.Wheel
