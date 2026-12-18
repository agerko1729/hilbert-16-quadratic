import EllipticRoute261
import WeakSide261

/-! Every centered one-cycle counterclockwise source with
one real direction and leading degree zero reaches a full
source half-neighborhood of a circuit-free weak field. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Node.Elliptic
open Chambers.Affine Wheel
variable {f g : Coeff} {K : Set Plane} {a b t : ℝ}

theorem inwards_available (h : Sole g) (hu : Usable g) (hr : Rotor g)
    (hi : ¬badInfinity g) (hc : ¬circuit g) (hf : Guard f K)
    (he : Enters g f K) (hp : RadialPull g K) : Hopf.available g := by
  have hm : ∀ᶠ k in 𝓝 g, k ∈ Hopf.plus → ∃ G, (field k).PeriodicOrbit G ∧ FourCycles.Surrounds G 0 := by
    filter_upwards [he.near hf,hp.near hf hr,hr.near,
      nearby (leading_of_good_infinity hi) h.simple h.2.1] with k he hp hr hh hk
    obtain ⟨G,hG,_,ha⟩ := hf.pull_orbit (hr hk.1) he (hp hk.1) hk.2 hh.2 hh.1
    exact ⟨G,hG,ha⟩
  have ht : Continuous (fun g => tr g 0) := by unfold tr;fun_prop
  filter_upwards [eventually_eventually_nhds.mpr hm,hu.near,h.near (leading_of_good_infinity hi),
    good_infinity_persists hi,Limit.simple_no_circuit h.simple hi hc] with k hh hu hs hi hc hk
  apply hu.regular (hs hk.1) hk.2.ne' hi hc
  filter_upwards [hh,ht.continuousAt.eventually_const_lt hk.2] with y hy ht hz
  exact hy ⟨hz,ht⟩

structure Endpoint (g : Coeff) : Prop where
  sole : Sole g
  trace : tr g 0=0
  rotor : Rotor g
  inf : ¬badInfinity g
  nodal : leadingTag g=0
  unique : angularTag g=1
  test : Usable g
  nocircuit : ¬circuit g
  barrier : ∃ f K, Guard f K ∧ RegularRim f K ∧ Enters g f K ∧ RadialPull g K

theorem Endpoint.available (h : Endpoint g) : Hopf.available g := by
  obtain ⟨f,K,hf,_,he,hp⟩ := h.barrier
  exact inwards_available h.sole h.test h.rotor h.inf h.nocircuit hf he hp

theorem Launch.arrival (h : Launch a b f) (hl : leadingTag f=0) (hc : Clean a b f) :
    let k := F a b f (reachTime a b f)
    Endpoint k ∧ Hopf.approaches f k := by
  let s := reachTime a b f
  let k := F a b f s
  have hk : Endpoint k := by
    refine ⟨h.sole s,h.at_end,h.rotates ⟨h.duration.le,le_rfl⟩,(h.infinity s).1,
      (h.lead s).trans hl,(h.infinity s).2,h.endpoint hl hc,h.no_circuit ⟨h.duration,le_rfl⟩,?_⟩
    obtain ⟨K,hK,_,h₀⟩ := h.occupied
    have hg := periodic_guard h.rotor h.source.2.1 hK.1 h₀
    have hv := RegularRim.of_orbit hK.1
    exact ⟨_,K,hg,hv,(turn h.definite h.duration).enters hv,(turn h.definite h.duration).pull hg hv⟩
  refine ⟨hk,Hopf.approaches_of_frequent hk.available ?_⟩
  have ht : Tendsto (F a b f) (𝓝[<] s) (𝓝 k) :=
    ((continuousF _ _ _).tendsto s).mono_left nhdsWithin_le_nhds
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h.duration),self_mem_nhdsWithin] with t ht ht'
  exact ⟨⟨(h.sole _).1,(h.lower ht').2.2.1⟩,h.advance hl hc ⟨le_of_lt ht,ht'⟩⟩

theorem Launch.access (h : Launch a b f) (hl : leadingTag f=0) :
    ∃ k, Endpoint k ∧ Hopf.approaches f k := by
  obtain ⟨g,hg,hj,hc⟩ := h.generic
  have hk := (tags_eq (mk_eq_of_joined hj.joined_subtype)).2.symm.trans hl
  obtain ⟨he,ha⟩ := hg.arrival hk hc
  exact ⟨_,he,ha.prepend hj⟩

theorem access (hf : f ∈ U) (h : Source f 0) (hr : Rotor f)
    (ho : (sizes f 0).2=1) (ha : angularTag f=1) (hl : leadingTag f=0) :
    ∃ k, Endpoint k ∧ Hopf.approaches f k := by
  have hi : ¬badInfinity f := fun he => (regular_iff _).mp hf (.inr (.inl he))
  have hd : delta f<0 := by
    rcases lt_or_gt_of_ne ((infinity_regular_iff _).mp hi).2 with hd|hd
    · exact hd
    have he : angularTag f=3 := ite_eq_left hd
    omega
  obtain ⟨a,b,hd,hk⟩ := has_Q hd
  exact (show Launch a b f from ⟨hd,hk,hf,h,hr,ho⟩).access hl

end Chambers.Node.Elliptic
