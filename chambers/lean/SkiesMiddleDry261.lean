import SkiesMiddleSource261

/-! An ordinary endpoint of a single finite-sector source
nest is an attracting weak focus without any outer guard. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median
open Chambers.Affine Chart Wheel Trine
variable {w z : Data} {s t:ℝ}
def NoWall (w : Data) := ∀K,¬Guard (core w) K
def Dry (w : Data) := Sheet w ∧ ell w<0 ∧ NoWall w
theorem NoWall.vacant (hh : NoWall w) (h : w.Roots) (hf : Turns w)
    (G : Set Plane) (hG : (field w.f).PeriodicOrbit G) : False := by
  have hg := (show Binest.Circle _ _ _ from ⟨hG,wraps h hf G hG,h.zn.2.1⟩).push (move h)
  rw [act_id,add_neg_cancel] at hg
  exact hh _ (periodic_guard (core_rotor h hf)
    (h.marked.2.1.2.trans_eq (track h).2.symm) hg.orbit hg.around)
theorem NoWall.clean (hh : NoWall w) (h : Sheet w) : Hopf.Clean w.f w.q := by
  have hf := weak_turns h.h h.ht
  have hs : Safe (core w) 0 := fun K hK _=>hh _ (hK.guard (core_rotor h.h hf)
    (h.h.marked.2.1.2.trans_eq (track h.h).2.symm))
  exact ⟨h.h.zn.2.1,h.h.marked.2.1.2,h.ht,h.h.regular_roots,h.h.chart.infty.1,
    core_safe h.h h.hs hf hs,fun _ _ hz=>hh.vacant h.h hf _ hz.projects,
    fun q hz hd ht=>weak_unique h.h hf q ⟨hz,hd,ht⟩⟩
theorem Dry.lifted (h : Dry w) : Lifted 1 w := by
  have ht := weak_turns h.1.h h.1.ht
  exact raised h.1.h ht one_ne_zero (by rw [h.1.ht,mul_zero]) (fun _=>h.2.1.ne)
    (Capture.nonneutral_of_hyperbolic (fun G hG=>(h.2.2.vacant h.1.h ht G hG).elim)) (h.2.2.clean h.1).nocircuit
theorem continuous_rate (h : w.Roots) : Continuous (fun t=>(atRate w t).f) := by
  simp only [atRate,h.tilt];exact (Tilt.cont w.f).comp (continuous_id.sub continuous_const)
theorem rate_ell (w : Data) (t : ℝ) : ell (atRate w t)=ell w := rfl

namespace Source
variable (h : Source w)
include h
theorem total (ht : t∈Ioc 0 (rate w)) : (field (atRate w t).f).cycles.encard=1 := by
  rw [(move (at_roots h.h t)).conjugacy.cycle_count,count_eq (h.joined ht),←(move h.h).conjugacy.cycle_count]
  exact congrArg Prod.fst h.one
theorem not_positive : ell w≤0 := by
  by_contra! hn
  let z := atRate w 0
  have hs := at_sheet h.h h.hu
  have hz : 0<ell z := hn
  have hp : NoWall z := out_weak hs.h hs.hs hs.ht (.inl hz)
  have hc := hp.clean hs
  obtain ⟨u,hu,he⟩ := first_mul hs.h hs.ht
  have hv : 0<Hopf.first z.f z.q := he.symm ▸ mul_pos hu hz
  have hh := hc.near (Hopf.cubic hc.zero hc.trace hc.positive hv.ne')
  have hr : Tendsto (fun t=>((atRate w t).f,w.q)) (𝓝[>] (0:ℝ)) (𝓝 (z.f,z.q)) :=
    (((continuous_rate h.h).prodMk continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
  have hj : ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioc 0 (rate w) := Ioc_mem_nhdsGT h.up
  obtain ⟨t,ht,ha⟩ := (hj.and (hr.eventually hh)).exists
  have he := (ha (at_roots h.h t).zn.2.1).1 (mul_pos (Median.at_pos h.h ht.1) hv)
  have hg := h.total ht
  rw [he.2,encard_empty] at hg
  exact zero_ne_one hg
theorem dry (he : ell w≠0) : Dry (atRate w 0) := by
  have hs := at_sheet h.h h.hu
  have hv : ell (atRate w 0)<0 := h.not_positive.lt_of_ne he
  obtain ⟨u,hu,hf⟩ := first_mul hs.h hs.ht
  refine ⟨hs,hv,fun K hK=>?_⟩
  have hm := move hs.h
  exact hK.source_wall (leading_of_good_infinity (mt hm.inverse.infinity hs.h.chart.infty.1))
    (simple_push hm hs.h.regular_roots) (hs.h.marked.2.1.2.trans_eq (track hs.h).2.symm)
    ((track hs.h).1.trans hs.ht) (by rw [first_core hs.h,hf];exact mul_neg_of_pos_of_neg hu hv) h.thin
theorem lifted (he : ell w≠0) (ht : t∈Icc 0 (rate w)) : Lifted 1 (atRate w t) := by
  rcases ht.1.eq_or_lt with hv|hv
  · rw [←hv];exact (h.dry he).lifted
  have hr := at_roots h.h t
  have hk := (move hr).regular.mp (h.joined ⟨hv,ht.2⟩).source_mem
  have hh := Median.at_pos h.h hv
  exact raised hr (at_turns h.h h.turns ht) one_ne_zero (by rw [one_mul];exact hh.le)
    (fun ht=>(hh.ne' ht).elim) (nonneutral hk) (h.drive ht).1
theorem lane (he : ell w≠0) : Lane 1 w (atRate w 0) := by
  have hh := arc h.up.le (fun _ _=>rt_smooth _ _) (fun _ _=>at_roots h.h _) (fun _ ht=>h.lifted he ht)
  rw [rt_self] at hh
  exact hh.symm
end Source
end Chambers.Skies.Median