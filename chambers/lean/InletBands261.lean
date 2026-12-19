import SpokeTest261
import SctDouble261

/-! The double trap for a strong source in the three-direction signed sector. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
open Spoke (Pair)
variable {f g k : Coeff} {K H G : Set Plane}

structure Double (f : Coeff) : Prop where
  simple : SimpleZeros f
  det : 0<Chambers.det f 0
  rotor : Rotor f
  trace : 0<tr f 0
  inf : ¬badInfinity f
  signed : Sector f
  lead : leadingTag f=0
  bands : ∃ g k K H, Bands f g k K H

namespace Double
variable (h : Double f)
include h

theorem finite : (zeros f).Finite := Zeros.finite (leading_of_good_infinity h.inf) h.simple

theorem near : ∀ᶠ F in 𝓝 f, vel F 0=0 → Double F := by
  obtain ⟨g,k,K,H,hb⟩ := h.bands
  have hl := leading_of_good_infinity h.inf
  have hd : Continuous (fun F => Chambers.det F 0) := by unfold Chambers.det;fun_prop
  have hc : Continuous (fun F => tr F 0) := by unfold tr;fun_prop
  filter_upwards [Zeros.simple_persists hl h.simple,hd.continuousAt.eventually_const_lt h.det,
    h.rotor.near,hb.near h.rotor,hc.continuousAt.eventually_const_lt h.trace,
    good_infinity_persists h.inf,h.signed.near h.inf,Zeros.leading_persists hl]
      with F hs hd hr hb ht hi ha hl hF
  exact ⟨hs,hd,hr hF,ht,hi,ha,hl.2.trans h.lead,_,_,_,_,hb hF⟩

theorem pair : Pair f 0 := by
  obtain ⟨g,k,K,H,hb⟩ := h.bands
  obtain ⟨I,J,hI,hi,_,hJ,hj,_,hn⟩ := hb.forces h.rotor h.det h.trace h.finite
  exact ⟨I,J,hI,hi,hJ,hj,hn⟩
theorem same {n : Plane} (hn : Tests.At f n) : n=0 :=
  (h.pair.same h.rotor.base h.det h.trace.ne' h.inf h.lead hn).symm
theorem good : ¬badFinite f := by
  rintro ⟨n,he,hd|⟨hd,ht⟩⟩
  · exact h.simple n he hd
  exact h.trace.ne' ((h.same ⟨he,hd,.inl ((field_trace _ _).trans ht)⟩) ▸ ht)
theorem surrounds (G : Set Plane) (hG : (field f).PeriodicOrbit G) : FourCycles.Surrounds G 0 :=
  h.pair.covers h.rotor.base h.det h.trace.ne' h.inf h.lead hG
theorem no_neutral (hu : Generic f) : ¬neutral f :=
  (hu.clean h.rotor.base h.trace h.pair.forced).no_neutral h.surrounds

theorem precisely {I J : Set Plane} (he : ¬neutral f) (hc : Tests.Ceiling (field f) 0)
    (hI : (field f).PeriodicOrbit I) (hJ : (field f).PeriodicOrbit J) (hn : I≠J) :
    (field f).nest 0={I,J} := by
  have hm (G) (hg : (field f).PeriodicOrbit G) : G∈(field f).nest 0 :=
    ⟨Return.orbit_isolated he hg,(field_eval _ _).trans h.rotor.base,h.surrounds _ hg⟩
  have hs : {I,J}⊆(field f).nest 0 := pair_subset (hm _ hI) (hm _ hJ)
  symm;apply (toFinite ({I,J}:Set (Set Plane))).eq_of_subset_of_encard_le hs
  rw [encard_pair hn];exact hc

theorem no_exterior (b : Bands f g k K H) (hu : Generic f)
    (hG : (field f).PeriodicOrbit G) (hE : G⊆(inner K)ᶜ) : False := by
  obtain ⟨I,J,hI,hi,hi',hJ,hj,hj',hn⟩ := b.forces h.rotor h.det h.trace h.finite
  have he := h.no_neutral hu
  have hm := h.precisely he (hu.ceiling h.rotor.base h.trace) hI hJ hn
  have hs : G∈(field f).nest 0 :=
    ⟨Return.orbit_isolated he hG,(field_eval _ _).trans h.rotor.base,h.surrounds G hG⟩
  rw [hm] at hs
  rcases hs with rfl|hs
  · exact b.outside h.rotor h.det hI hi hi' hE
  have hs : G=J := hs
  subst G
  obtain ⟨z,_,_,_,rfl⟩ := hJ
  exact hE (mem_range_self 0) (hj' (mem_range_self 0))

theorem no_network (n : Guard f G) (hs : Separate f G) : False := by
  obtain ⟨g,k,K,H,hb⟩ := h.bands
  obtain ⟨p,hp,he⟩ := n.knot hs
  have hn := n.nonzero hp.1
  obtain ⟨r,hr,hq⟩ := hb.big.point hn
  have hl : r<1 := by
    by_contra! ht
    apply hn
    apply hb.push.sole _ he
    rcases ht.eq_or_lt with ht|ht
    · rw [←ht,one_smul] at hq
      exact Guard.rim_closure hq
    have hh := rim_inner hq ⟨(inv_pos.mpr hr).le,inv_lt_one_of_one_lt₀ ht⟩
    rw [inv_smul_smul₀ hr.ne'] at hh
    exact subset_closure hh
  have hm := h.near.and (hb.near h.rotor)
  have hv : Tendsto (fun d => bias f (-d)) (𝓝[>] (0:ℝ)) (𝓝 f) := by
    simpa only [neg_one_mul] using bias_limit f (-1)
  obtain ⟨d,hd,hm⟩ := (eventually_mem_nhdsWithin.and (hv.eventually (eventually_eventually_nhds.mpr hm))).exists
  let A := bias f (-d)
  have hA : Double A := hm.self_of_nhds.1 (h.rotor.biased _).base
  have he : Tendsto (tilt A) (𝓝 (0:Plane)) (𝓝 A) := by simpa only [tilt_base] using (tilt_cont A).tendsto 0
  obtain ⟨v,hu,hm,hv⟩ := ((hA.signed.dense hA.inf).and_eventually
    ((he.eventually hm).and (tilt_bound hd n.compact_inner))).exists
  let F := tilt A v
  have hz : vel F 0=0 := (hA.rotor.tilted _).base
  obtain ⟨h₁,h₂⟩ := hm
  have h₁ := h₁ hz
  have h₂ := h₂ hz
  have ho : Out f F G := by
    intro q hq
    refine ⟨d-Wheel.slope v q,sub_pos.mpr (abs_lt.mp (hv _ hq)).2,?_⟩
    rw [show F=tilt (bias f (-d)) v from rfl,tilt_vel,bias_vel]
    module
  obtain ⟨J,hJ,hout,_⟩ := ho.pull_shell n h₁.rotor h₂.big h₂.out.exits h₁.finite
    (rim_inner hp ⟨hr.le,hl⟩) (fun e => inner_ne e hq.1)
  exact h₁.no_exterior h₂ hu hJ hout

end Double
end Chambers.Sct.Inlet
