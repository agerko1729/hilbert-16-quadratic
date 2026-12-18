import SecBands261
import SecPullShell261
import WeakSingle261
import SctGerm261

/-! An outward comparison enclosing a second orbit
excludes a saddle network. Such a network would close an
additional forward annulus under small inward radial
perturbations. The same perturbations reach generic charts. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct
open Node.Elliptic (Sole)
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane}

theorem Sector.ceiling (h : Sector f) (hf : f∈U) (hz : vel f 0=0) (ht : 0<tr f 0) :
    Tests.Ceiling (field f) 0 := by
  have hi : ¬badInfinity f := fun h => (regular_iff _).mp hf (.inr (.inl h))
  have hm := (Capture.upper f hf).mark hf hz
  have hh : Tendsto (fun v : Plane => (Wheel.tilt f v,(0:Plane))) (𝓝 0) (𝓝 (f,0)) := by
    simpa [Wheel.tilt_base] using ((Wheel.tilt_cont f).prodMk (continuous_const (y:=(0:Plane)))).tendsto 0
  obtain ⟨v,hv,he⟩ := ((h.dense hi).and_eventually (hh.eventually hm)).exists
  have hz' : vel (Wheel.tilt f v) 0=0 := by simp [Wheel.tilt_vel,hz]
  change (sizes f 0).2≤2
  rw [←he hz']
  exact hv.ceiling hz' (ht.trans_eq (Wheel.tilt_trace f v).symm)

structure DoubleTrap (f : Coeff) : Prop where
  sole : Sole f
  rotor : Rotor f
  trace : 0<tr f 0
  inf : ¬badInfinity f
  signed : Sector f
  lead : leadingTag f=0
  bands : ∃ g k K H, Bands f g k K H

namespace DoubleTrap
variable (h : DoubleTrap f)
include h

theorem finite : (zeros f).Finite := Zeros.finite (leading_of_good_infinity h.inf) h.sole.simple

theorem near : ∀ᶠ F in 𝓝 f, vel F 0=0 → DoubleTrap F := by
  obtain ⟨g,k,K,H,hb⟩ := h.bands
  have hl := leading_of_good_infinity h.inf
  have hc : Continuous (fun F => tr F 0) := by unfold tr;fun_prop
  filter_upwards [h.sole.near hl,h.rotor.near,hb.near h.rotor,hc.continuousAt.eventually_const_lt h.trace,
    good_infinity_persists h.inf,h.signed.near h.inf,Zeros.leading_persists hl]
      with F hs hr hb ht hi ha hl hF
  exact ⟨hs hF,hr hF,ht,hi,ha,hl.2.trans h.lead,_,_,_,_,hb hF⟩

theorem no_exterior (b : Bands f g k K H) (hu : Generic f)
    (hG : (field f).PeriodicOrbit G) (hE : G⊆(inner K)ᶜ) : False := by
  obtain ⟨I,J,hI,hi,hi',hJ,hj,hj',hn⟩ := b.forces h.rotor h.sole.2.1 h.trace h.finite
  have he := hu.two_clean h.sole h.trace hI hJ hn
  have hm := h.sole.pair he (hu.ceiling h.sole.1 h.trace) hI hJ hn
  have hs : G∈(field f).nest 0 :=
    ⟨Return.orbit_isolated he hG,(field_eval _ _).trans h.sole.1,h.sole.surrounds G hG⟩
  rw [hm] at hs
  rcases hs with rfl|hs
  · exact b.outside h.rotor h.sole.2.1 hI hi hi' hE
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
  have hA : DoubleTrap A := hm.self_of_nhds.1 (h.rotor.biased _).base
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

theorem nocircuit : ¬circuit f := by
  intro he
  obtain ⟨G,hG,hs⟩ := h.sole.network h.rotor h.inf (by rw [h.lead];norm_num) he
  exact h.no_network hG hs

theorem tested : Tested f := by
  have hf : Node.Source f 0 := ⟨h.sole.1,h.sole.2.1,h.trace,h.sole.2.2⟩
  refine ⟨hf.goodFinite,h.inf,h.nocircuit,fun hu => ?_⟩
  obtain ⟨_,_,_,_,hb⟩ := h.bands
  obtain ⟨I,J,hI,_,_,hJ,_,_,hn⟩ := hb.forces h.rotor h.sole.2.1 h.trace h.finite
  exact (regular_iff _).mpr (by
    rintro (e|e|e|e)
    · exact hf.goodFinite e
    · exact h.inf e
    · exact hu.two_clean h.sole h.trace hI hJ hn e
    exact h.nocircuit e)

theorem traced : Traced f := h.near.mono fun _ hg hk => (hg hk.1).tested

theorem count (hf : f∈U) : (sizes f 0).2=2 := by
  obtain ⟨_,_,_,_,hb⟩ := h.bands
  obtain ⟨I,J,hI,_,_,hJ,_,_,hn⟩ := hb.forces h.rotor h.sole.2.1 h.trace h.finite
  change ((field f).nest 0).encard=2
  rw [h.sole.pair (nonneutral hf) (h.signed.ceiling hf h.sole.1 h.trace) hI hJ hn,encard_pair hn]

theorem localClass : Sct.localClass f := h.traced.localClass h.sole.1 h.trace.le h.inf h.signed

theorem not_falling (hk : Node.Elliptic.falling f) : False := by
  obtain ⟨he,hn⟩ := h.signed.opposed h.sole.1 h.trace.le hk
  obtain ⟨_,_,_,_,hb⟩ := h.bands
  obtain ⟨I,J,hI,hi,_,hJ,hj,_,hne⟩ := hb.forces h.rotor h.sole.2.1 h.trace h.finite
  have hn := hn.no_neutral h.sole.surrounds
  have hz := (field_eval _ _).trans h.sole.1
  exact hne (he ⟨Return.orbit_isolated hn hI,hz,hi⟩ ⟨Return.orbit_isolated hn hJ,hz,hj⟩)

theorem same_trace (he : vel f (peg 1)=0) : 0<tr f (peg 1) := by
  by_contra! hn
  let k : Coeff := fun i => if i=8 then 1 else 0
  let G := fun (t : ℝ) => f-t • k
  have hc : Continuous G := by unfold G;fun_prop
  have ht : Tendsto G (𝓝[>] (0:ℝ)) (𝓝 f) := by
    simpa only [G,zero_smul,sub_zero] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  obtain ⟨t,ht,hh⟩ := (eventually_mem_nhdsWithin.and (ht.eventually h.near)).exists
  have h₁ : vel (G t) 0=0 := by simpa [vel,hom,G,k] using h.sole.1
  have h₂ : vel (G t) (peg 1)=0 := by simpa [vel,hom,peg,G,k] using he
  have hd := hh h₁
  obtain ⟨p,_,_,hp⟩ := hd.sole.companion hd.inf hd.lead
  have e := (hp _ h₂).resolve_left (by simp [peg])
  apply hd.not_falling
  intro q hq hnq
  rw [(hp _ hq).resolve_left hnq,←e,show tr (G t) (peg 1)=tr f (peg 1)-t by simp [tr,peg,G,k];ring]
  exact (sub_lt_self _ ht).trans_le hn

end DoubleTrap
end Chambers.Sct
