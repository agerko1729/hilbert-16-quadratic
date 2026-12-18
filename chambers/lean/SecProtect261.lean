import SecPersist261
import GuardLimit261
import SecForward261

/-! A transported strict guard traps a periodic orbit of all
nearby centered strong source fields inside a fixed compact
set. The conclusion remains valid on the angular wall. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel.AngleMap
open Chambers.Affine Lift
variable {L : AngleMap} {f g : Coeff} {K : Set Plane} {t : ℝ} {z : ℝ → Space}

theorem launch (h : Guard g K) (hf : Rotor f) :
    ∃ z, Trajectory f z ∧ 0 < (z 0).2 ∧ L.R (affine (z 0)) ∈ inner K ∧ 0 < spin f (affine (z 0)) := by
  obtain ⟨v,hv,ha⟩ := has_root f
  obtain ⟨s,hs,hk⟩ := h.point (L.Rne hv)
  let p := (1/2:ℝ) • (s • v)
  have hj : L.R p ∈ inner K := by rw [show p=(1/2:ℝ) • (s • v) from rfl,L.scale,L.scale];exact rim_inner hk (by norm_num)
  have hp : 0 < spin f p := by
    unfold p
    rw [smul_smul,hf.scale,ha,mul_zero,add_zero]
    exact mul_pos (sq_pos_of_pos (by positivity)) (hf.rot _ hv)
  obtain ⟨z,hz,hz'⟩ := Solution.complete f (up_disk p)
  have hw : 0 < (z 0).2 := by rw [hz]; exact up_pos _
  have he : affine (z 0) = p := by rw [hz,affine_up]
  have hm : Chambers.compact f (z 0) ≠ 0 := by
    intro ht
    have hv := (finite_zero hw.ne' ht).2
    rw [he] at hv
    exact spin_move hp hv
  exact ⟨z,hz'.trajectory hm,hw,he.symm ▸ hj,he.symm ▸ hp⟩

theorem pulls.speed (hp : L.pulls f K) (hr : Rotor f) (hz : Trajectory f z)
    (hw : 0 < (z 0).2) (ha : 0 < spin f (affine (z 0)))
    (hm : ∀ t ≥ 0, affine (z t) ∈ L.disk K) (ht : 0 ≤ t) :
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

theorem pull_orbit (h : Guard g K) (hr : Rotor f) (he : L.enters g f K) (hp : L.pulls f K)
    (ht : 0 < tr f 0) (hd : 0 < det f 0) (hf : (zeros f).Finite) :
    ∃ G, (field f).PeriodicOrbit G ∧ G ⊆ L.disk K := by
  obtain ⟨z,hz,hw,hp',ha⟩ := launch (L:=L) h hr
  obtain ⟨d,hd,hu⟩ := energy_floor ⟨hr.base,hd,ht⟩ hz hw
  let S := L.disk K ∩ {p | 0 ≤ spin f p} ∩ {p | d ≤ Collar.energy f 0 p}
  have hc : Continuous (Collar.energy f 0) := by
    unfold Collar.energy Collar.metric Collar.dot act;fun_prop
  have hs : Box f S := ⟨hr,((L.compact h.compact_inner).inter_right (isClosed_le continuous_const
    (spin_cont f))).inter_right (isClosed_le continuous_const hc),by
      intro q hq he
      have hh := hp.sole hq.1.1 he
      have hx : d ≤ Collar.energy f 0 0 := hh ▸ hq.2
      simp [Collar.energy,Collar.metric,Collar.dot,act_zero] at hx
      exact hd.not_ge hx,fun _ h => h.1.2⟩
  have hm (t : ℝ) (ht : 0 ≤ t) : affine (z t)∈L.disk K := subset_closure (he.run h hz hw hp' ht)
  obtain ⟨G,hg,hh⟩ := hs.forward hf hz hw ((eventually_ge_atTop 0).mono
    fun t ht => ⟨⟨hm t ht,(hp.speed hr hz hw ha hm ht).le⟩,hu t ht⟩)
  exact ⟨G,hg,fun _ ht => (hh ht).1.1⟩

open Node.Elliptic
theorem protects (h : Guard g K) (hr : Rotor f) (he : L.enters g f K) (hp : L.pulls f K)
    (hs : Sole f) (hl : LeadingRegular f) : ∀ᶠ G in 𝓝 f, vel G 0=0 → Protected G := by
  have hm : ∀ᶠ k in 𝓝 f, k∈Hopf.plus → ∃ H, (field k).PeriodicOrbit H ∧ H⊆L.disk K := by
    filter_upwards [he.near h,hp.near h hr,hr.near,nearby hl hs.simple hs.2.1] with k he hp hr hh hk
    exact pull_orbit h (hr hk.1) he (hp hk.1) hk.2 hh.2 hh.1
  filter_upwards [eventually_eventually_nhds.mpr hm,hp.near h hr] with G hg hp hG
  exact ⟨L.disk K,L.compact h.compact_inner,fun _ hh => (hp hG).sole hh,hg⟩

end Chambers.Wheel.AngleMap

namespace Chambers.Node.Elliptic
open Chambers.Affine Wheel
variable {g : Coeff}

theorem Weak.traced_of_protected (h : Weak g) (ht : Testable g) (hp : Protected g) : Traced g := by
  have hc := h.protected_no_circuit ht hp
  obtain ⟨B,_,_,hp⟩ := hp
  have hl := leading_of_good_infinity h.inf
  have hm : ∀ᶠ k in 𝓝 g, k ∈ Hopf.plus → ∃ G, (field k).PeriodicOrbit G ∧ FourCycles.Surrounds G 0 := by
    filter_upwards [hp,h.sole.near hl] with k hp hs hk
    obtain ⟨G,hG,_⟩ := hp hk
    exact ⟨G,hG,(hs hk.1).surrounds _ hG⟩
  have ht : Continuous (fun g => tr g 0) := by unfold tr;fun_prop
  filter_upwards [eventually_eventually_nhds.mpr hm,h.sole.near hl,good_infinity_persists h.inf,
    Limit.simple_no_circuit h.sole.simple h.inf hc,Zeros.leading_persists hl,Hopf.angular_persists h.inf]
      with k hh hs hi hc hl ha hk
  have hs' := hs hk.1
  refine ⟨(show Source k 0 from ⟨hk.1,hs'.2.1,hk.2,hs'.2.2⟩).goodFinite,hi,hl.2.trans h.nodal,
    ha.trans h.unique,hc,fun hu => hu.regular hs' hk.2.ne' hi hc ?_⟩
  filter_upwards [hh,ht.continuousAt.eventually_const_lt hk.2] with y hy ht hz
  exact hy ⟨hz,ht⟩

end Chambers.Node.Elliptic
