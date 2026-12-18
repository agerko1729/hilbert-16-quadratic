import AscendBasinInlet261

/-! A shared knot ensures that every marked orbit of
the inward-biased field launches inside the guard. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine Lift
variable {f g k : Coeff} {K H G : Set Plane} {z : ℝ → Space} {a b t d : ℝ}

theorem Guard.rim_spin (h : Guard f G) (hg : (field f).PeriodicOrbit G) {p : Plane}
    (hp : p∈G) : 0<spin f p := by
  rcases h.moving (h.orbit_rim hg hp) with hm|hm
  · exact hm
  obtain ⟨u,hu,hu',⟨T,hT,hp'⟩,rfl⟩ := hg
  obtain ⟨t,rfl⟩ := hp
  exact ((show FourCycles.Loop (field f) from ⟨u,hu,hu',T,hT,hp'⟩).regular t ((field_eval ..).trans hm)).elim

theorem Follows.contains (hc : Follows f g K) (h : Guard g K) (hk : Separate g K)
    (hd : d<0) (hg : (field (bias f d)).PeriodicOrbit G) (H : Guard (bias f d) G) : G⊆inner K := by
  obtain ⟨q,hq,he⟩ := h.knot hk
  have hn := h.nonzero hq.1
  have hz : spin (bias f d) q=0 := by rw [bias_spin,spin,hc.aligned q hq he];simp [wedge]
  obtain ⟨r,hr,ha⟩ := H.point hn
  have ht : r < 1 := by
    by_contra! hu
    rcases hu.eq_or_lt with he|he'
    · rw [←he,one_smul] at ha
      exact (H.rim_spin hg ha.1).ne' hz
    have hp := rim_inner ha ⟨(inv_pos.mpr hr).le,inv_lt_one_of_one_lt₀ he'⟩
    rw [inv_smul_smul₀ hr.ne'] at hp
    exact (H.positive hp hn).ne' hz
  have hx : (G∩inner K).Nonempty := ⟨_,ha.1,rim_inner hq ⟨hr.le,ht⟩⟩
  obtain ⟨z,T,hz,hK⟩ := Lift.of_periodic hg
  rw [←lift_eq hK] at hx ⊢
  obtain ⟨_,⟨t,rfl⟩,hi⟩ := hx
  rintro _ ⟨s,rfl⟩
  obtain ⟨a,ha,he⟩ := hz.periodic.exists_mem_Ico hz.pos s t
  have hm := h.inlet_run H.toRotor hz.toTrajectory (hc.pulls h hd).1 (hz.interior t) hi ha.1
  simpa [←he] using hm

theorem Guard.bias_exit (h : Guard f H) (hd : 0<d) : Exits (bias f d) f H := by
  intro p hp
  rcases h.moving hp with he|he
  · left
    have hm : wedge (vel (bias f d) p) (vel f p)=d*spin f p := by
      rw [bias_vel];unfold wedge spin;dsimp [wedge];ring
    rw [hm]
    exact mul_pos hd he
  exact .inr ⟨he,d,hd,by rw [bias_vel,he,zero_add]⟩

namespace Guard
variable (h : Guard g K) (hr : Rotor f)
include h hr

theorem inlet_shell (b : Guard k H) (he : Inlet f g K) (hp : RadialPull f K) (hi : Exits f k H)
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
  have hk (t : ℝ) (ht : 0≤t) := subset_closure (h.inlet_run hr hT he hw (hh.symm ▸ hm) ht)
  have hu (t : ℝ) (ht : 0≤t) : affine (z t) ∈ S := by
    refine ⟨⟨hk t ht,fun he => ho ?_⟩,(hp.speed hr hT hw (hh.symm ▸ ha) hk ht).le⟩
    rw [←hh]
    exact b.run_exit hr hT hi (hT.height_pos hw t) he ht
  obtain ⟨G,hg,hG⟩ := hs.forward hf hT hw ((eventually_ge_atTop 0).mono hu)
  exact ⟨G,hg,fun _ hx => (hG hx).1.2,h.center (fun _ hx => (hG hx).1.1) hg
    fun _ ht => hp.sole (subset_closure ht)⟩

end Guard
end Chambers.Wheel
