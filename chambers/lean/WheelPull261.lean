import WheelCross261
import WheelAnnular261

/-! Periodic orbits forced by two strict field comparisons. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine Lift
variable {f g k : Coeff} {K H G : Set Plane} {z : ℝ → Space} {a b t : ℝ}

def RadialPull (f : Coeff) (K : Set Plane) :=
  ∀ p ∈ closure (inner K), p ≠ 0 → ∀ s : ℝ, vel f p = s • p → s < 0

def RadialPush (f : Coeff) (K : Set Plane) :=
  ∀ p ∈ closure (inner K), p ≠ 0 → ∀ s : ℝ, vel f p = s • p → 0 < s

theorem RadialPull.sole (hp : RadialPull f K) {p : Plane} (hh : p ∈ closure (inner K))
    (hv : vel f p=0) : p=0 := by
  by_contra hn; exact lt_irrefl _ (hp _ hh hn 0 (by simp [hv]))

theorem RadialPush.sole (hp : RadialPush f K) {p : Plane} (hh : p ∈ closure (inner K))
    (hv : vel f p=0) : p=0 := by
  by_contra hn; exact lt_irrefl _ (hp _ hh hn 0 (by simp [hv]))

theorem spin_diff (hz : Trajectory f z) (hw : 0 < (z 0).2) :
    Differentiable ℝ (fun t => spin f (affine (z t))) := by
  have hh : Differentiable ℝ (spin f) := by unfold spin vel hom wedge;fun_prop
  intro t;exact (hh _).comp t (hz.affine_rate (hz.height_pos hw t).ne').differentiableAt

theorem RadialPull.speed (hp : RadialPull f K) (hr : Rotor f) (hz : Trajectory f z)
    (hw : 0 < (z 0).2) (ha : 0 < spin f (affine (z 0)))
    (hm : ∀ t ≥ 0, affine (z t) ∈ closure (inner K)) (ht : 0 ≤ t) :
    0 < spin f (affine (z t)) := by
  rcases ht.eq_or_lt with rfl|ht
  · exact ha
  apply FourCycles.Excursion.upcross (f:=fun t => spin f (affine (z t))) ht
    (fun u _ => spin_diff hz hw u) _ ha.le
  intro u hu he
  have hw := hz.height_pos hw u
  have hn : affine (z u) ≠ 0 := fun he => hz.affine_moving hw.ne' (he.symm ▸ hr.base)
  obtain ⟨r,hv⟩ := Equator.proportional hn he
  rw [(spin_d hr hz hw he hv).deriv]
  exact neg_pos.mpr (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hw
    (hp _ (hm _ hu.1) hn r hv)) (hr.rot _ hn))

theorem RadialPush.speed (hp : RadialPush f K) (hr : Rotor f) (hz : Trajectory f z)
    (hw : 0 < (z 0).2) (ha : 0 < spin f (affine (z 0)))
    (hm : ∀ t ≤ 0, affine (z t) ∈ closure (inner K)) (ht : t ≤ 0) :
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

namespace Guard
variable (h : Guard g K) (hr : Rotor f)
include h hr

theorem entered (he : Enters f g K) (hg : (field f).PeriodicOrbit G)
    (hs : G ⊆ closure (inner K)) : G ⊆ inner K := by
  obtain ⟨z,T,hz,hG⟩ := Lift.of_periodic hg
  rw [←lift_eq hG] at hs ⊢
  rintro _ ⟨t,rfl⟩
  rcases h.closure_cases (hs (mem_range_self t)) with hc|hc
  · exact hc
  obtain ⟨u,hu⟩ := (h.enter_past hr hz.toTrajectory (hz.interior t) hc he).exists
  exact (hu (hs (mem_range_self u))).elim

theorem pull_orbit (he : Enters f g K) (hp : RadialPull f K)
    (ht : 0 < tr f 0) (hd : 0 < det f 0) (hf : (zeros f).Finite) :
    ∃ G, (field f).PeriodicOrbit G ∧ G ⊆ inner K ∧ FourCycles.Surrounds G 0 := by
  obtain ⟨z,hz,hw,hp',ha⟩ := h.launch hr
  obtain ⟨d,hd,hu⟩ := energy_floor ⟨hr.base,hd,ht⟩ hz hw
  let S := closure (inner K) ∩ {p | 0 ≤ spin f p} ∩ {p | d ≤ Collar.energy f 0 p}
  have hc : Continuous (Collar.energy f 0) := by
    unfold Collar.energy Collar.metric Collar.dot act;fun_prop
  have hs : Box f S := ⟨hr,(h.compact_inner.inter_right (isClosed_le continuous_const
    (spin_cont f))).inter_right (isClosed_le continuous_const hc),by
      intro q hq he
      have hh := hp.sole hq.1.1 he
      have hx : d ≤ Collar.energy f 0 0 := hh ▸ hq.2
      simp [Collar.energy,Collar.metric,Collar.dot,act_zero] at hx
      exact hd.not_ge hx,fun _ h => h.1.2⟩
  have hm (t : ℝ) (ht : 0 ≤ t) := subset_closure (h.run_enter hr hz he hw hp' ht)
  obtain ⟨G,hg,hh⟩ := hs.forward hf hz hw ((eventually_ge_atTop 0).mono
    fun t ht => ⟨⟨hm t ht,(hp.speed hr hz hw ha hm ht).le⟩,hu t ht⟩)
  have hG : G ⊆ closure (inner K) := fun _ ht => (hh ht).1.1
  exact ⟨G,hg,h.entered hr he hg hG,h.center hG hg fun _ hh => hp.sole (subset_closure hh)⟩

theorem push_orbit (b : Guard k H) (he : Exits f g K) (hp : RadialPush f K) (hi : Enters f k H)
    (hf : (zeros f).Finite) {q : Plane} (hm : q ∈ inner K) (ho : q ∉ inner H) (ha : 0 < spin f q) :
    ∃ G, (field f).PeriodicOrbit G ∧ G ⊆ (inner H)ᶜ ∧ FourCycles.Surrounds G 0 := by
  let S := (closure (inner K) ∩ (inner H)ᶜ) ∩ {p | 0 ≤ spin f p}
  have hs : Box f S := ⟨hr,(h.compact_inner.inter_right (inner_open b.finiteSize.isClosed).isClosed_compl).inter_right
    (isClosed_le continuous_const (spin_cont f)),fun _ hx he =>
      hx.1.2 ((hp.sole hx.1.1 he).symm ▸ b.origin),fun _ h => h.2⟩
  obtain ⟨z,hz,hz'⟩ := Solution.complete f (up_disk q)
  have hw : 0 < (z 0).2 := by rw [hz];exact up_pos _
  have hh : affine (z 0)=q := by rw [hz,affine_up]
  have hn : compact f (z 0) ≠ 0 := fun he => spin_move ha (hh ▸ (finite_zero hw.ne' he).2)
  have hT := hz'.trajectory hn
  have hk (t : ℝ) (ht : t≤0) := subset_closure (h.run_exit hr hT he hw (hh.symm ▸ hm) ht)
  have hu (t : ℝ) (ht : t≤0) : affine (z t) ∈ S := by
    refine ⟨⟨hk t ht,fun he => ho ?_⟩,(hp.speed hr hT hw (hh.symm ▸ ha) hk ht).le⟩
    rw [←hh]
    exact b.run_enter hr hT hi (hT.height_pos hw t) he ht
  obtain ⟨G,hg,hG⟩ := hs.backward hf hT hw hu
  exact ⟨G,hg,fun _ hx => (hG hx).1.2,h.center (fun _ hx => (hG hx).1.1) hg
    fun _ ht => hp.sole (subset_closure ht)⟩

end Guard
end Chambers.Wheel
