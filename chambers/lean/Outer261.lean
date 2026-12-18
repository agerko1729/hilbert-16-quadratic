import CompactLines261

/-! Affine Lyapunov collars also exclude support points of networks
visiting infinity. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Network
open Chambers.Affine
variable {f : Coeff} {p : Plane} (hv : vel f p = 0) (hd : 0 < det f p)
include hv hd

private theorem limit_depth {a : Space} {z : ℝ → Space} {l : Filter ℝ}
    (ha : saddle f a) (hl : Tendsto z l (𝓝 a)) (hn : ∀ t, (z t).2 ≠ 0) :
    Tendsto (Collar.depth f p ∘ (affine ∘ z)) l (𝓝 0) := by
  by_cases hw : a.2 = 0
  · let L := fun q : Space => Collar.energy f p (q.1-q.2 • p)
    let R := fun q : Space => q.2^2*Collar.radius f p
    have hc : Continuous L := by unfold L Collar.energy Collar.metric Collar.dot act; fun_prop
    have hr : Continuous R := by unfold R; fun_prop
    have hu : a.1 ≠ 0 := by intro h; have hh := ha.1.1; simp [h,hw] at hh
    have he : R a < L a := by
      simpa [R,L,hw] using (mul_pos hd (sq_pos hu)).trans_le (Collar.lower f p a.1)
    have ht := hl.eventually (hr.continuousAt.eventually_lt hc.continuousAt he)
    refine tendsto_congr' ?_ |>.mpr tendsto_const_nhds
    filter_upwards [ht] with t ht
    have he : (z t).1-(z t).2 • p = (z t).2 • (affine (z t)-p) := by
      ext <;> simp [affine] <;> field_simp [hn t]
    unfold R L at ht
    rw [he,Collar.energy_scale] at ht
    exact max_eq_left (sub_nonpos.mpr ((mul_lt_mul_iff_right₀ (sq_pos_of_ne_zero (hn t))).mp ht).le)
  have hs := (ha.2.2.resolve_right fun h => hw h.1).2
  have hz : affine a ≠ p := fun he => (he ▸ hs).not_gt hd
  have hh := Collar.exceeds hv hd (finite_zero hw ha.2.1).2 hz
  have he : Collar.depth f p (affine a) = 0 := max_eq_left (sub_nonpos.mpr hh.le)
  have hc : ContinuousAt affine a := by unfold affine; fun_prop
  rw [←he]; exact (Collar.continuous_depth _ _).continuousAt.tendsto.comp (hc.tendsto.comp hl)

theorem outer_clock {N : Network f} {q : Space} (hq : q ∈ N.support) (hw : q.2 ≠ 0) :
    Collar.radius f p ≤ Collar.energy f p (affine q-p) := by
  rcases hq with hq|⟨i,j,z,e,t,rfl⟩
  · have ha := N.isSaddle hq
    have hs := (ha.2.2.resolve_right fun h => hw h.1).2
    exact (Collar.exceeds hv hd (finite_zero hw ha.2.1).2 (fun he => (he ▸ hs).not_gt hd)).le
  have hp (u : ℝ) := (e.orbit.height_pos (lt_of_le_of_ne (e.orbit.mem t).2 hw.symm) u).ne'
  refine Collar.avoid hv hd (q:=affine ∘ z) hp ?_ (fun t => e.orbit.affine_rate (hp t))
    (.inr ⟨limit_depth hv hd (N.isSaddle e.left) e.start hp,
      limit_depth hv hd (N.isSaddle e.right) e.stop hp⟩) t
  intro s he
  change affine (z s) = p at he
  exact e.orbit.affine_moving (hp s) (he ▸ hv)

theorem strong_cut (N : Network f) {v : Plane} (hs : Collar.Strong f p v) :
    N.Sided (line p v) := by
  apply N.strict_cut
  intro q hq h
  by_cases hw : q.2 = 0
  · have hu : q.1 ≠ 0 := by intro h; have hh := (disk_mem hq).1; simp [h,hw] at hh
    simp only [line,hw,zero_smul,sub_zero] at h
    obtain ⟨s,he⟩ := Equator.proportional hs.nonzero h
    have hn : s ≠ 0 := by intro h; rw [he,h,zero_smul] at hu; exact hu rfl
    rw [hw,he]
    have ht : wedge v (hom f (s • v) 0) = s^2*ang f v := by simp [wedge,ang,hom]; ring
    rw [ht]
    exact mul_pos (sq_pos_of_ne_zero hn) hs.1
  rw [finite_line p v hw] at h
  have hh := hs.cross hv hd (outer_clock hv hd hq hw) ((mul_eq_zero.mp h).resolve_left hw)
  rw [hom_affine hw]
  have he : wedge v (q.2^2 • vel f (affine q)) = q.2^2*wedge v (vel f (affine q)) := by
    simp [wedge]; ring
  rw [he]; exact mul_pos (sq_pos_of_ne_zero hw) hh

end Chambers.Network