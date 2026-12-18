import DuplexReduce261
import ShiftDouble261

/-! The outstanding comparison for the equal-source row concerns
a real exterior periodic orbit, never a polycycle or an orbit at
the other source. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Twin.Branch
open Chambers.Affine Wheel
variable {a : Pair} {e : ℝ}

abbrev lastField (a : Pair) := a.form (-a.β)
theorem Survivor.deadline (h : Survivor a e) : -a.β<e := (neg_le_abs _).trans_lt h.trace
theorem zero_rate (a : Pair) : tr (lastField a) (1,0)=0 := by rw [a.rate];ring
theorem Survivor.other (h : Survivor a e) : 0<tr (lastField a) (-1,0) := by
  rw [a.rate];linarith only [h.side]

theorem Survivor.clear (h : Survivor a e) :
    ¬circuit (lastField a) ∧ ∀ G,(field (lastField a)).PeriodicOrbit G → FourCycles.Surrounds G (1,0) := by
  have hc := h.launch.source_clear h.deadline (zero_rate _).ge h.other
  have hv := h.launch.safe h.deadline (zero_rate _).ge
  exact ⟨h.launch.toRailData.ahead h.launch.sign hv hc.safe,h.launch.toRailData.located h.launch.sign hc.none⟩

theorem Survivor.before (h : Survivor a e) : ∀ᶠ t in 𝓝[>] (-a.β),
    a.form t∈U ∧ 0<tr (a.form t) (1,0) ∧ Tests.At (a.form t) (1,0) := by
  filter_upwards [eventually_mem_nhdsWithin,(eventually_lt_nhds h.deadline).filter_mono nhdsWithin_le_nhds] with t ht he
  change -a.β<t at ht
  have hp : 0<tr (a.form t) (1,0) := by rw [a.rate];linarith only [ht]
  have hq : 0<tr (a.form t) (-1,0) := by rw [a.rate];linarith only [ht,h.side]
  exact ⟨h.launch.step h.simple t ⟨he,hp,mul_pos hq (a.source h.trace (by norm_num))⟩,hp,h.launch.showUp he hp.le⟩

theorem Survivor.periodic (h : Survivor a e) :
    ∃ G, (field (lastField a)).PeriodicOrbit G ∧ FourCycles.Surrounds G (1,0) := by
  have hi := h.launch.sign
  have hs := h.launch.toRailData
  by_contra! hn
  have hc : Hopf.Clean (lastField a) (1,0) :=
    ⟨a.root hi,a.regular_axis hs.good hi,zero_rate _,hs.simple _,(hs.inf _).1,h.clear.1,
      fun _ _ hz => hn _ hz.projects (h.clear.2 _ hz.projects),
      fun _ hp hd he => (hs.marks hp hd).resolve_right (fun hh => h.other.ne' (hh ▸ he))⟩
  have hf : 0<Hopf.first (lastField a) (1,0) := h.repels
  have ht := hc.near (Hopf.cubic hc.zero hc.trace hc.positive hf.ne')
  let N := fun t => (a.form t,((1,0):Plane))
  have hu : Continuous N := a.cont.prodMk continuous_const
  obtain ⟨t,⟨hg,he,hv⟩,hh⟩ := (h.before.and (((hu.tendsto _).eventually ht).filter_mono nhdsWithin_le_nhds)).exists
  have hk := (hh hv.zero).1 (mul_pos he hf)
  obtain ⟨G,hG,_⟩ := hv.showUp.resolve_left (fun hh => he.ne' ((field_trace _ _).symm.trans hh))
  obtain ⟨z,T,hz,_⟩ := Lift.of_periodic hG
  have hnil : (field (a.form t)).cycles=∅ := hk.2
  have hh : (sphereOrbits (a.form t)).Nonempty := ⟨_,z,T,hz,rfl⟩
  rw [sphere_eq_liftSet (nonneutral hg),hnil,image_empty] at hh
  simp at hh

end Chambers.Twin.Branch