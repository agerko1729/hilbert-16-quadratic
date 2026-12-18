import SctTrapped261

/-! A comparison need only be non-strict. A variable radial
    tilt makes it strict while leaving both the angular
    velocity and access to generic charts unchanged. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f g k : Coeff} {K H : Set Plane} {d : ℝ} {p : Plane}

theorem Advance.outwards (h : Advance f g) (ho : Out k f K) (hg : Guard g K) :
    Exits k g K ∧ RadialPush k K := by
  constructor
  · intro p hp
    obtain ⟨d,hd,he⟩ := ho _ (Guard.rim_closure hp)
    have hu : vel k p=vel (bias f d) p := by rwa [bias_vel]
    have hv := h.exits hg hd _ hp
    rwa [←hu] at hv
  intro p hp hn s he
  obtain ⟨d,hd,hh⟩ := ho _ hp
  exact h.push hg hd _ hp hn s (by rw [bias_vel,←hh,he])

theorem Advance.conflict_tilt (h : Advance f g) (hg : Guard g K) (hd : 0<d)
    (hf : Guard (bias f (2*d)) H) (he : RegularRim (bias f (2*d)) H)
    (hp : p∈H) (hk : p∈inner K) (hv : 0<spin f p)
    (hr : Rotor f) (ht : 0<tr (bias f d) 0) (hl : LeadingRegular (bias f d))
    (hs : SimpleZeros (bias f d)) (hdet : 0<det (bias f d) 0) :
    ∀ᶠ v in 𝓝 (0:Plane), ¬noPair (tilt (bias f d) v) := by
  have hu : Tendsto (tilt (bias f d)) (𝓝 0) (𝓝 (bias f d)) := by
    simpa only [tilt_base] using (tilt_cont (bias f d)).tendsto 0
  filter_upwards [tilt_bound hd hg.compact_inner,tilt_bound hd hf.compact_inner,
    hu.eventually (nearby hl hs hdet)] with v h₁ h₂ h₃ hn
  let k := tilt (bias f d) v
  have ho : Out k f K := by
    intro p hp
    refine ⟨d+slope v p,by linarith only [(abs_lt.mp (h₁ p hp)).1],?_⟩
    rw [show k=tilt (bias f d) v from rfl,tilt_vel,bias_vel,add_smul,add_assoc]
  have hi : Out (bias f (2*d)) k H := by
    intro p hp
    refine ⟨d-slope v p,sub_pos.mpr (abs_lt.mp (h₂ p hp)).2,?_⟩
    rw [show k=tilt (bias f d) v from rfl,tilt_vel,bias_vel,bias_vel]
    module
  have hr := (hr.biased d).tilted v
  have ha := hi.enters hf he
  obtain ⟨G,hG,hG',hs⟩ := hf.pull_orbit hr ha (hi.pull hf he) ((tilt_trace _ _).symm ▸ ht) h₃.2 h₃.1
  have hx : 0<spin k p := by
    rw [show k=tilt (bias f d) v from rfl,tilt_spin,bias_spin];exact hv
  obtain ⟨h₁,h₂⟩ := h.outwards ho hg
  obtain ⟨J,hJ,hJ',hb⟩ := hg.push_orbit hr hf h₁ h₂ ha h₃.1 hk (fun h => inner_ne h hp) hx
  have hq := hn ⟨hG,hs⟩ ⟨hJ,hb⟩
  rw [←hq] at hJ'
  obtain ⟨_,_,_,_,rfl⟩ := hG
  exact hJ' (mem_range_self 0) (hG' (mem_range_self 0))

end Chambers.Wheel

namespace Chambers.Sct
open Wheel Chambers.Affine
open Node.Elliptic (Sole Trap Related one_at)
variable {f g k : Coeff} {K : Set Plane}

theorem tested_trap (hs : Sole g) (hr : Rotor g) (hi : ¬badInfinity g)
    (hc : ¬circuit g) (hb : Trap g) : Traced g := by
  have hl := leading_of_good_infinity hi
  filter_upwards [hb.birth hr hl hs.simple hs.2.1,hs.near hl,good_infinity_persists hi,
    Limit.simple_no_circuit hs.simple hi hc] with k hh hs hi hc hk
  have hs := hs hk.1
  have hf := (show Node.Source k 0 from ⟨hk.1,hs.2.1,hk.2,hs.2.2⟩).goodFinite
  refine ⟨hf,hi,hc,fun hu => (regular_iff _).mpr ?_⟩
  rintro (e|e|e|e)
  · exact hf e
  · exact hi e
  · exact (hu.clean hk.1 hk.2 ((hh hk).robust hf hi hc hs.surrounds)).no_neutral hs.surrounds e
  exact hc e

structure Entry (g : Coeff) : Prop where
  sole : Sole g
  rotor : Rotor g
  trace : 0≤tr g 0
  sector : Sector g

structure Sealed (g : Coeff) : Prop extends Entry g where
  safe : ¬circuit g
  trap : Trap g

theorem Sealed.traced (h : Sealed g) : Traced g :=
  tested_trap h.sole h.rotor h.sector.infty.1 h.safe h.trap

theorem Sealed.localClass (h : Sealed g) : localClass g :=
  h.traced.localClass h.sole.1 h.trace h.sector.infty.1 h.sector

theorem Sealed.thin (h : Sealed g) (hf : Related f g) (ho : (field f).cycles.encard=1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), LeadingRegular (bias g t) ∧ Sole (bias g t) ∧
      ∃ᶠ v in 𝓝 (0:Plane), noPair (tilt (bias g t) v) := by
  have hi := h.sector.infty.1
  have hl := leading_of_good_infinity hi
  have he := hf.and (h.traced.and (h.sole.near hl))
  have hv : Tendsto (bias g) (𝓝[>] (0:ℝ)) (𝓝 g) := by simpa only [one_mul] using bias_limit g 1
  filter_upwards [self_mem_nhdsWithin,hv.eventually (eventually_eventually_nhds.mpr he),
    hv.eventually (h.sector.near hi)] with t ht he hs
  have hr := h.rotor.biased t
  have ha : 0<tr (bias g t) 0 := by rw [bias_tr];exact add_pos_of_nonneg_of_pos h.trace (mul_pos two_pos ht)
  refine ⟨leading_of_good_infinity hs.infty.1,he.self_of_nhds.2.2 hr.base,?_⟩
  have hm : Tendsto (tilt (bias g t)) (𝓝 0) (𝓝 (bias g t)) := by
    simpa only [tilt_base] using (tilt_cont (bias g t)).tendsto 0
  apply ((hs.dense hs.infty.1).and_eventually (hm.eventually he)).mono
  rintro v ⟨hk,hf,hb,hc⟩
  have he := (hr.tilted v).base
  have hplus : tilt (bias g t) v ∈ Hopf.plus := ⟨he,(tilt_trace _ _).symm ▸ ha⟩
  have hv := (hb hplus).assess hk
  exact (noPair_near hv he (one_at (hf hplus hv) (hc he) ho).le).self_of_nhds he

end Chambers.Sct
