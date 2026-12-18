import SctRecede261
import ShiftSafe261

/-! A forced surrounding orbit provides a strict outer
    inward barrier. It can be moved to any earlier point
    of the limiting shear. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct
open Wheel Chambers.Affine
open Node.Elliptic (Trap)
variable {f g : Coeff} {P : Base} {s t : ℝ}

theorem regular_forced (hu : f∈U) (he : vel f 0=0) (hc : (sizes f 0).2≠0) : Tests.Forced f 0 := by
  have hh := (Capture.upper _ hu).mark hu he
  have hv : Continuous (fun g : Coeff => (g,(0:Plane))) := by fun_prop
  filter_upwards [(hv.tendsto f).eventually hh] with g hg he
  obtain ⟨G,hG,_,hs⟩ := occupied_iff.mpr ((congrArg Prod.snd (hg he)).trans_ne hc)
  exact ⟨G,hG.1,hs⟩

theorem trapped (h : Tests.Forced f 0) (hr : Rotor f) (hd : 0<det f 0) : Trap f := by
  have hc : Continuous (fun f => det f 0) := by unfold det;fun_prop
  obtain ⟨d,hd,h,ha⟩ := (eventually_mem_nhdsWithin.and
    ((bias_limit f 1).eventually (h.and (hc.continuousAt.eventually_const_lt hd)))).exists
  simp only [one_mul] at h ha
  obtain ⟨K,hK,hs⟩ := h (hr.biased d).base
  have hn := periodic_guard (hr.biased d) ha hK hs
  have hm := RegularRim.of_orbit hK
  have ho : Out (bias f d) f K := fun p _ => ⟨d,hd,bias_vel ..⟩
  exact ⟨_,_,hn,ho.enters hn hm,ho.pull hn hm⟩

namespace Base

theorem advance (P : Base) (h : s≤t) : Advance (P.F 0 t) (P.F 0 s) := by
  constructor
  · intro p;rw [F,F,SaddleForm.vel_left,SaddleForm.vel_left,turns]
    exact mul_nonneg (sub_nonneg.mpr h) (by positivity)
  intro p hp
  change p∈zeros (leftPair P.W (P.B 0 s)) at hp
  rw [Node.left_zeros (P.norm le_rfl s).ne'] at hp
  change p∈zeros (leftPair P.W (P.B 0 t))
  rwa [Node.left_zeros (P.norm le_rfl t).ne']

theorem Valid.back (h : P.Valid) (ht : t∈Ioo 0 (P.stop 0))
    (hu : Tests.Forced (P.F 0 t) 0) (hs : 0≤s) (hle : s≤t) : Trap (P.F 0 s) := by
  have hrot := h.rotor ⟨ht.1.le,ht.2⟩
  have hh := h.sole le_rfl t
  have hb := Sct.trapped hu hrot hh.2.1
  apply hb.motion hrot (leading_of_good_infinity (h.sector ht.1.le).infty.1) hh.simple hh.2.1
    _ (h.rotor ⟨hs,hle.trans_lt ht.2⟩) (P.advance hle)
  rw [mark];have :=ht.1;positivity

theorem Valid.zero_access (v : P.Valid) (hd : P.d=0) (h : P.Supported) (hf : P.Carries f) :
    Base.access f := by
  let Q := fun t : ℝ => (((P.a,P.b),(P.h+(1+P.z^2)*t,t)),P.z)
  have hq : Q 0=P := by simp only [Q,mul_zero,add_zero];rw [←hd];rfl
  have hc : Continuous Q := by unfold Q;fun_prop
  have hv : Tendsto Q (𝓝[>] (0:ℝ)) (𝓝 P) := by
    rw [←hq];exact (hc.tendsto _).mono_left nhdsWithin_le_nhds
  have hg : Continuous (fun Q : Base => (-Q.h)^2-4*Q.a*Q.b) := by unfold Base.h a b;fun_prop
  have hk : Continuous (fun Q : Base => Q.w-Q.k) := by unfold w k z d b a;fun_prop
  obtain ⟨t,ht,hf,hg,hk,hh⟩ := (eventually_mem_nhdsWithin.and ((hv.eventually (hf.near h)).and
    ((hv.eventually (hg.continuousAt.eventually_lt_const (sub_neg.mpr v.gap.2))).and
    ((hv.eventually (hk.continuousAt.eventually_lt_const (sub_neg.mpr v.middle))).and
    (hv.eventually (cont_first.continuousAt.eventually_lt_const (v.negative hd.le))))))).exists
  have hV : Valid (Q t) := by
    refine ⟨⟨v.gap.1,sub_neg.mp hg⟩,?_,sub_neg.mp hk,v.pos⟩
    have he := v.zero
    rw [cubic,hd] at he
    change P.z^3-t*P.z^2+(1+P.b-P.a)*P.z+(P.h+(1+P.z^2)*t-t)=0
    linear_combination he
  exact ⟨Q t,hV,ht,hh,hf hV⟩

theorem Valid.nonnegative (h : P.Valid) (ht : t∈Ioo 0 (P.stop 0)) (hd : 0≤P.d)
    (hu : P.F 0 t∈U) (hc : (sizes (P.F 0 t) 0).2=2) : Base.access (P.F 0 t) := by
  obtain ⟨hs,hf⟩ := h.strong ht hu hc
  rcases hd.eq_or_lt with he|hd
  · exact h.zero_access he.symm hs hf
  have hh := regular_forced hu (P.origin ..) (by rw [hc];norm_num)
  have hb := h.back ht hh le_rfl ht.1.le
  rw [start] at hb
  exact h.access hb hd hf

theorem Valid.resonance (v : P.Valid) (ht : t∈Ioo 0 (P.stop 0))
    (hr : Tests.Forced (P.F 0 t) 0) (he : tr (P.F 0 t) (peg 1)=0) : P.Supported := by
  obtain ⟨s,hs,hh⟩ := ((show ∀ᶠ s in 𝓝[>] t,s∈Ioo t (P.stop 0) from Ioo_mem_nhdsGT ht.2).and
    ((((P.continuousF 0).tendsto t).eventually (eventually_eventually_nhds.mpr hr)).filter_mono
      nhdsWithin_le_nhds)).exists
  apply v.forced ⟨ht.1.trans hs.1,hs.2⟩ _ hh
  rw [flow] at he ⊢
  have hp : 0<1+P.k+P.z^2-0 := by have := v.slope;simp only [sub_zero];positivity
  linarith only [mul_lt_mul_of_pos_right hs.1 hp,he]

end Base
end Chambers.Sct
