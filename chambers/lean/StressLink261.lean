import StressShear261
/-! Two ordered propagation rules for weak endpoints.
The bare side excludes even a guard with a saddle knot. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd.Stress
open Chambers.Affine Wheel
variable {s : Step} {P R : SecPair.Base} {a : ℝ} {f : Coeff} {K : Set Plane}
theorem regular_guard (h : Guard f K) (hr : RegularRim f K) : Candidate f K := by
  refine ⟨h,fun z hz hv=>.inl ?_⟩
  by_contra hn
  exact spin_move (hr.strict h hz hn) hv
theorem clean (w : Lobe P) (h : Clear P.W 0) (he : ∀K,¬Candidate P.W K) : Hopf.Clean P.W 0 := by
  have hr : Rotor P.W := SecWeak.rotor ..
  refine ⟨hr.base,w.mark.det,(SecWeak.origin ..).2.1,w.simple,w.inf,?_,?_,fun _=>h.weak⟩
  · apply h.free w.inf w.dir w.simple w.full hr.base w.mark.det
    intro K hK _
    have hg:=hK.guard hr w.mark.det
    refine he _ ⟨hg,?_⟩
    intro p hp hv
    rcases hg.closure_cases hp with hp|hp
    · left;by_contra hn;exact spin_move (hg.positive hp hn) hv
    exact .inr (w.solo _ hv (hK.knots _ hp.1 hv).le)
  exact fun _ _ hz=>he _ (regular_guard (periodic_guard hr w.mark.det hz.projects (h.alone _ hz.projects))
    (RegularRim.of_orbit hz.projects))

theorem mirror_clean (h : Hopf.Clean f 0) : Hopf.Clean (reflect f) 0 := by
  let k:=mirror_push f
  have ha := k.forward 0
  have hb := k.eigenvalues 0
  simp only [act_zero,add_zero,h.zero,h.trace] at ha hb
  refine ⟨ha,hb.2.symm ▸ h.positive,hb.1,Wheel.simple_push k h.simple,
     mt k.inverse.infinity h.infinite,mt k.inverse.orbital.carry_circuit h.nocircuit,?_,?_⟩
  · intro z T hz
    obtain ⟨w,S,hw,_⟩:=Lift.of_periodic (k.conjugacy.symm.periodic hz.projects)
    exact h.no_orbit _ _ hw
  intro p hp hd ht
  obtain ⟨z,rfl⟩:=Wheel.surj_frame k p
  rw [(k.eigenvalues z).1] at ht
  rw [(k.eigenvalues z).2] at hd
  rw [h.only _ ((Wheel.frame_zeros k z).mp hp) hd ht,act_zero,add_zero]

theorem twin_clean (h : Hopf.Clean P.W 0) : Hopf.Clean (twin P).W 0 := by
  rw [twin_W];exact (mirror_clean h).reverse

theorem no_period (h : Hopf.Clean P.W 0) (hs : 0<P.first) :
    ∀ᶠg in 𝓝 P.W,g∈Hopf.plus → ∀G,¬(field g).PeriodicOrbit G := by
  have hl:=P.value.symm ▸ hs
  have he := h.near (Hopf.cubic h.zero h.trace h.positive hl.ne')
  have ht := (continuous_id.prodMk continuous_const : Continuous (fun g : Coeff => (g,(0:Plane)))).tendsto P.W
  filter_upwards [ht.eventually he] with g hh hg G hG
  obtain ⟨hu,hv⟩:=(hh hg.1).1 (mul_pos hg.2 hl)
  have hj:=Return.orbit_isolated (nonneutral hu) hG
  rw [hv] at hj
  exact hj

theorem repelling_barrier (h : Hatched P.W) (w : Lobe P) (hs : 0<P.first) (hc : Clear P.W 0) :
    ∃K,Candidate P.W K := by
  by_contra! he
  have hh:=no_period (clean w hc he) hs
  obtain ⟨t,hp,hu,hv⟩ := (eventually_mem_nhdsWithin.and ((Step.strain_lim P).eventually (h.and hh))).exists
  have ht:=Step.strain_plus (R:=P) hp
  obtain ⟨G,hG,_⟩:=hu ht
  exact hv ht G hG

structure Link (s : Step) (R : SecPair.Base) : Prop where
  base : Lobe s.P
  side : s.P.r<0
  seat : 0<landing s.P
  ahead : 0<s.t
  cone : ∃a>0,a<1 ∧ s.useful a
  fit : s.matchAt R
  final : Lobe R

theorem Link.clears (h : Link s R) (hd : R.d<0) (hf : 0<R.first)
   (hu : Hopf.Clean R.W 0) : ∀K,¬Candidate s.P.W K := by
  intro K hK
  obtain ⟨a,ha,hb,hw⟩:=h.cone
  have hi : s.Held a 0 K := ⟨by rwa [←Inject.bare],h.base,h.side,by simpa [Inject.land] using h.seat,
    le_rfl,h.ahead,ha,hb,hw⟩
  have he:=(Step.strain_lim R).eventually (no_period hu hf)
  obtain ⟨t,⟨G,hG⟩,hp,ht⟩:=((hi.springs h.fit h.final hd).and (he.and self_mem_nhdsWithin)).exists
  exact hp (Step.strain_plus ht) _ hG

theorem Link.grows (h : Link s R) (hu : Hatched s.P.W) : Hatched R.W := by
  have hb : Tendsto (Inject.boost s.P) (𝓝[>] 0) (𝓝 s.P.W) := by
    have hh : Continuous (Inject.boost s.P) := by unfold Inject.boost;fun_prop
    rw [Inject.bare];exact (hh.tendsto 0).mono_left nhdsWithin_le_nhds
  have hl : ∀ᶠ c in 𝓝[>] (0:ℝ),0<Inject.land s.P c ∧ (1+s.P.u)*c<2 := by
    have hh : Continuous (Inject.land s.P) := by unfold Inject.land;fun_prop
    have hd : Continuous (fun c:ℝ=>(1+s.P.u)*c) := by fun_prop
    exact (((hh.tendsto 0).eventually_const_lt (by simpa [Inject.land] using h.seat)).and
      ((hd.tendsto 0).eventually_lt_const (by norm_num))).filter_mono nhdsWithin_le_nhds
  obtain ⟨c,hc,⟨hl,ht⟩,hg⟩ := (eventually_mem_nhdsWithin.and (hl.and (hb.eventually hu))).exists
  have hr:=Inject.rotor h.base hc ht
  have hm:=Inject.traces s.P c
  obtain ⟨K,hK,he⟩:=hg ⟨hr.base,hm.1.symm ▸ mul_pos (add_pos one_pos h.base.up) hc⟩
  have hk:=periodic_guard hr (hm.2.1.symm ▸ one_pos) hK he
  have hv:=RegularRim.of_orbit hK
  obtain ⟨a,ha,hb,hw⟩:=h.cone
  exact (show s.Held a c K from ⟨regular_guard hk hv,h.base,h.side,hl,hc.le,h.ahead,ha,hb,hw⟩).sustains h.fit h.final hv
end Chambers.Fence.Crowd.Stress
