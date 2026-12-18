import CrowdThreadJoin261
/-! Preserve the marked orbit under small source detunings,
constant changes of clock and direct linear maps. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine Wheel
variable {P : SecPair.Base} {f k g : Coeff} {M : Matrix2} {c : ℝ}
def Hatched (k : Coeff) := ∀ᶠ g in 𝓝 k, g∈Hopf.plus → Inject.Marked g
theorem Hatched.near (h : Hatched k) : ∀ᶠ g in 𝓝 k,Hatched g := eventually_eventually_nhds.mpr h

theorem marked_clock (hc : 0<c) (h : Inject.Marked f) : Inject.Marked (c • f) := by
  obtain ⟨G,hG,hm⟩ := h
  let q:=clockChange f c hc.ne'
  exact ⟨_,q.periodic hG,FourCycles.Conjugacy.surrounds_map q.map hm⟩

theorem Hatched.scale (h : Hatched k) (hc : 0<c) : Hatched (c • k) := by
  have hv : Continuous (fun g : Coeff => c⁻¹ • g) := by fun_prop
  have he : Tendsto (fun g : Coeff => c⁻¹ • g) (𝓝 (c • k)) (𝓝 k) := by
    simpa only [inv_smul_smul₀ hc.ne'] using hv.tendsto (c • k)
  filter_upwards [he.eventually h] with g hh hg
  have ht : c⁻¹ • g ∈ Hopf.plus := by
    refine ⟨?_,?_⟩
    · rw [vel,smul_hom,←vel,hg.1,smul_zero]
    rw [smul_tr];exact mul_pos (inv_pos.mpr hc) hg.2
  simpa only [smul_inv_smul₀ hc.ne'] using marked_clock hc (hh ht)

theorem Hatched.direct (h : Hatched k) (hc : 0<determinant M) :
    Hatched (change M 0 k) := by
  have hd := det_inv_pos hc
  have hv : Continuous (change (inv M) 0) := continuous_iff_continuousAt.mpr
    (fun _ => change_contAt continuousAt_const continuousAt_const continuousAt_id hd.ne')
  have he : Tendsto (change (inv M) 0) (𝓝 (change M 0 k)) (𝓝 k) := by
    simpa only [linear_reverse hc.ne'] using hv.tendsto (change M 0 k)
  filter_upwards [he.eventually h] with g hh hg
  have hp := change_spec (inv M) 0 g hd.ne'
  have ht : change (inv M) 0 g ∈ Hopf.plus := by
    have h₁ := hp.forward 0
    have h₂ := (hp.eigenvalues 0).1
    simp only [hg.1,act_zero,add_zero] at h₁ h₂
    exact ⟨h₁,h₂.symm ▸ hg.2⟩
  obtain ⟨G,hG,hm⟩ := hh ht
  have ha' : hp.conjugacy.map 0=0 := by change act _ 0+0=0;simp [act_zero]
  have hu : hp.conjugacy.symm.map 0=0 := hp.conjugacy.map.symm_apply_eq.mpr ha'.symm
  have hh := FourCycles.Conjugacy.surrounds_map hp.conjugacy.symm.map hm
  rw [hu] at hh
  exact ⟨_,hp.conjugacy.symm.periodic hG,hh⟩


theorem Endpoint.hatched {a b : ℝ} {s : Plane} (h : Endpoint f a b s) : Hatched f := by
  obtain ⟨g,K,hg,_,he,hp⟩ := h.barrier
  have hr := h.rotor
  have hi := h.inf
  have hs := h.simple
  have hm : ∀ᶠ k in 𝓝 f, k ∈ Hopf.plus → ∃ G, (field k).PeriodicOrbit G ∧ FourCycles.Surrounds G 0 := by
    filter_upwards [he.near hg,hp.near hg hr,hr.near,Wheel.nearby (leading_of_good_infinity hi) hs h.active.det] with k he hp hr hh hk
    obtain ⟨G,hG,_,ha⟩ := hg.pull_orbit (hr hk.1) he (hp hk.1) hk.2 hh.2 hh.1
    exact ⟨G,hG,ha⟩
  exact hm
theorem Lobe.seen_of (w : Lobe P) (h : Hatched P.W) : w.path.seen.Nonempty := by
  have ht : Tendsto P.F (𝓝[>] (0:ℝ)) (𝓝 P.W) := by
    rw [←P.begin];exact (w.path.cont.tendsto _).mono_left nhdsWithin_le_nhds
  have hs : ∀ᶠt in 𝓝[>] (0:ℝ),t∈w.path.interval := Ioo_mem_nhdsGT P.length
  obtain ⟨t,ht,he⟩ := (hs.and (ht.eventually h)).exists
  obtain ⟨G,hg,hm⟩ := he ⟨(w.path.rotor _ ht).base,w.path.trace _ ht⟩
  obtain ⟨x,hx⟩ := w.path.crossing ht hg hm
  exact ⟨t,x,G,hx⟩

theorem Lobe.born_sign (w : Lobe P) (hd : 0<P.d) (h : Hatched P.W) : P.first<0 := by
  obtain ⟨t,ht⟩ := w.seen_of h
  rcases lt_trichotomy P.first 0 with hf|hf|hf
  · exact hf
  · exact ((show Edge P from ⟨w,hd,hf⟩).no_seen ht).elim
  exact (w.repels hd hf ht).elim

theorem Bench.approached (h : Hopf.approaches f g) (ho : (field f).cycles.encard ≤ 1) : Bench.Sound g := by
  filter_upwards [h] with y hj hp _
  have hu := hj hp
  have he := mk_eq_of_joined hu.joined_subtype
  have ht : (sphereOrbits f).encard = (sphereOrbits y).encard :=
    Capture.count_constant.apply_eq_of_isPreconnected isPreconnected_connectedComponent
      (ConnectedComponents.coe_eq_coe'.mp he) mem_connectedComponent
  rw [sphere_count_eq (nonneutral hu.source_mem),sphere_count_eq (nonneutral hu.target_mem)] at ht
  have hv := encard_le_one_iff_subsingleton.mp (ht.symm.trans_le ho)
  exact fun _ hx _ hy => hv (Return.orbit_isolated (nonneutral hu.target_mem) hx.1)
    (Return.orbit_isolated (nonneutral hu.target_mem) hy.1)


theorem Lobe.clean_right (w : Lobe P) (hd : 0<P.d) (ha : 0<landing P) (h : Hatched P.W)
    (hf : Hopf.approaches f P.W) (ho : (field f).cycles.encard≤1) : Hopf.Clean P.W 0 := by
  have hp:=w.born_sign hd h
  have hr:=w.rightward hd hp.le
  apply w.clean_of (w.reverse_clear hr ha hp)
  exact fun _ hk => (Bench.approached hf ho).no_wall hk w.simple w.mark.det (SecWeak.origin ..).2.1 w.inf w.lead w.dir (P.value.trans_lt hp)
end Chambers.Fence.Crowd
