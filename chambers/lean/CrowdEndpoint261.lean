import CrowdRelative261
/-! Weak limit of an inward turn. The guard and the absence of
other nests together give a full open sector of regular fields. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
open Node.Elliptic (F code reachTime)
open Wheel (Rotor Guard RegularRim Enters RadialPull)
variable {f g : Coeff} {a b : ℝ} {s m : Plane}

theorem Only.push {M : Matrix2} {u : Plane} (h : Only f m) (k : Pushes M u f g) :
    Only g (act M m+u) := by
  apply Only.pull k.inverse
  simpa [act_add,inv_act _ _ k.nonsingular] using h

theorem Shoots.axis_of (h : Shoots f a b s) {p : Offset.Raw} {M : Matrix2} {u : Plane}
    (k : Pushes M u f p.make) (hd : 0<determinant M) (hb : p.B≠0) (hy : (act M s+u).2=0) :
    Only f 0 ∧ ¬circuit f := by
  have hz : vel p.make (act M s+u)=0 := by rw [k.forward,h.station,act_zero]
  have he := (rectangular _).xy hz
  change (act M s+u).1*(act M s+u).2= -p.g at he
  rw [hy,mul_zero] at he
  have hg := neg_eq_zero.mp he.symm
  refine ⟨Only.pull k (fun _=>line_only hg (h.active.push k) (rotor_high k hd h.rotor) hb),?_⟩
  apply mt k.orbital.carry_circuit
  apply line_free (mt k.inverse.infinity h.inf)
    ((Node.Elliptic.direct_tags k h.inf hd).2.symm.trans h.dir)
    (Wheel.simple_push k h.simple) (h.full.push k) hg hy ((k.eigenvalues s).2.trans_lt h.saddle)
  intro z hz hd'
  obtain ⟨q,rfl⟩ := Wheel.surj_frame k z
  rw [(k.eigenvalues q).2] at hd'
  rw [h.unique q ((Wheel.frame_zeros k q).mp hz) hd']

structure Endpoint (f : Coeff) (a b : ℝ) (s : Plane) : Prop extends Shoots f a b s where
  side : 0≤depth a f s
  trace : tr f 0=0
  test : (seen a f).B≠0
  tilt : (seen a f).g<0 → 0≤(seen a f).B
  sole : Only f 0
  nocircuit : ¬circuit f
  barrier : ∃ g K, Guard g K ∧ RegularRim g K ∧ Enters f g K ∧ RadialPull f K

theorem Endpoint.available (h : Endpoint f a b s) : Hopf.available f := by
  obtain ⟨g,K,hg,_,he,hp⟩ := h.barrier
  have hr := h.rotor
  have hi := h.inf
  have hs := h.simple
  have hm : ∀ᶠ k in 𝓝 f, k ∈ Hopf.plus → ∃ G, (field k).PeriodicOrbit G ∧ FourCycles.Surrounds G 0 := by
    filter_upwards [he.near hg,hp.near hg hr,hr.near,Wheel.nearby (leading_of_good_infinity hi) hs h.active.det] with k he hp hr hh hk
    obtain ⟨G,hG,_,ha⟩ := hg.pull_orbit (hr hk.1) he (hp hk.1) hk.2 hh.2 hh.1
    exact ⟨G,hG,ha⟩
  let k := h.toShoots.toTurnBase
  have hc := (h.sole.push k.push).relative k.model h.toShoots.high (Wheel.simple_push k.push hs)
    (mt k.push.inverse.orbital.carry_circuit h.nocircuit) h.test k.push k.direct
  have ht : Continuous (fun g => tr g 0) := by unfold tr;fun_prop
  have hv := (continuous_id.prodMk continuous_const : Continuous (fun g : Coeff=>(g,(0:Plane)))).tendsto f
  filter_upwards [eventually_eventually_nhds.mpr hm,hc,hr.near,h.full.near hi hs,hv.eventually
    (h.sole.near_finite hi hs hr.base), good_infinity_persists hi,Limit.simple_no_circuit hs hi h.nocircuit,
    hv.eventually (Zeros.det_continuous.continuousAt.eventually_const_lt h.active.det)]
    with k hh hu hr hs hf hi hc hd hk
  apply hu.regular (hr hk.1) hs (hf hk.1 hk.2.ne') hi hc hd _ hk.2.ne'
  filter_upwards [hh,ht.continuousAt.eventually_const_lt hk.2] with y hy ht hz
  exact hy ⟨hz,ht⟩

theorem Venture.arrival (h : Venture a b f s) (hk : RegularTurn a b f s) (hu : Uncut a b f s) :
    let g := F a b f (reachTime a b f)
    Endpoint g a b s ∧ Hopf.approaches f g := by
  let r := reachTime a b f
  let g := F a b f r
  have hc : ∀ᶠ t in 𝓝[<] r,t∈Ico 0 r := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h.duration),self_mem_nhdsWithin] with t ht ht'
    exact ⟨ht.le,ht'⟩
  have hy : 0≤depthAt a b f s r := ge_of_tendsto ((h.reaches.tendsto r).mono_left nhdsWithin_le_nhds)
    (hc.mono (fun t ht=>(hu t ht).le))
  have hv := h.shoots ⟨h.duration.le,le_rfl⟩
  have he : code a g≠0 := (hk _ ⟨h.duration,le_rfl⟩ hy).resolve_left
    (fun he=>trace_ne_zero he 0 hv.active.zero hv.active.det h.at_end)
  have hb := hv.toTurnBase.nonflat he
  have hs : Only g 0 ∧ ¬circuit g := by
    rcases hy.eq_or_lt with hy|hy
    · exact hv.axis_of hv.toTurnBase.push hv.toTurnBase.direct hb hy.symm
    exact ⟨(h.other_clear ⟨h.duration,le_rfl⟩ hy).only,h.circuit_free ⟨h.duration,le_rfl⟩ hy⟩
  have hh : Endpoint g a b s := by
    refine ⟨hv,hy,h.at_end,hb,h.slope_end ⟨h.duration,le_rfl⟩,hs.1,hs.2,?_⟩
    obtain ⟨K,hK,_,h₀⟩ := h.occupied
    have hg := Wheel.periodic_guard h.rotor h.det_pos hK.1 h₀
    have hv := RegularRim.of_orbit hK.1
    exact ⟨_,K,hg,hv,(Node.Elliptic.turn h.pos h.duration).enters hv,(Node.Elliptic.turn h.pos h.duration).pull hg hv⟩
  refine ⟨hh,Hopf.approaches_of_frequent hh.available ?_⟩
  have ht : Tendsto (F a b f) (𝓝[<] r) (𝓝 g) :=
    ((Node.Elliptic.continuousF _ _ _).tendsto r).mono_left nhdsWithin_le_nhds
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards [hc] with t ht
  exact ⟨⟨(h.fixed _ _).mpr h.rotor.base,h.lower ht.2⟩,h.walk hk ht (fun u hh=>(hu _ ⟨hh.1,hh.2.trans_lt ht.2⟩).le)⟩
end Chambers.Fence.Crowd
