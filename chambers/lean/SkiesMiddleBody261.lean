import SkiesMiddleRetreat261
import SkiesMiddleSingle261
import CrowdWindow261

/-! A pair of periodic images forces the middle-root
return test without an assumption of regularity. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median
open Chambers.Affine Wheel Trine
variable {f g : Coeff} {p : Plane} {w : Data}
def Enclosed (f : Coeff) (p : Plane) := ∀G,(field f).PeriodicOrbit G→FourCycles.Surrounds G p
theorem Enclosed.push {M : Matrix2} {u : Plane} (h : Enclosed f p) (ha : Pushes M u f g) :
    Enclosed g (act M p+u) := by
  intro G hG
  let b := ha.conjugacy
  have hh : FourCycles.Surrounds (b.map.symm '' G) p := h _ (b.symm.periodic hG)
  have hv := FourCycles.Conjugacy.surrounds_map b.map hh
  rw [image_image] at hv
  simp only [Homeomorph.apply_symm_apply,image_id'] at hv
  exact hv
theorem Frame.inside (h : Frame f p) (hf : tr f p^2<4*det f p) : Enclosed f p := by
  obtain ⟨w,M,u,hw,hu,ha,rfl⟩ := h
  rw [(ha.eigenvalues _).1,(ha.eigenvalues _).2] at hf
  exact (show Enclosed w.f w.q from wraps hw hf).push ha
theorem Frame.steady (h : Frame f p) (ht : 0<tr f p) :
    Sct.Stable (field f) p ∧ Tests.Ceiling (field f) p := by
  obtain ⟨w,M,u,hw,hu,ha,rfl⟩ := h
  rw [(ha.eigenvalues _).1] at ht
  refine ⟨?_,pass_ceiling ha (ceiling hw hu.le ht.ne')⟩
  have hv := stable hw hu.le ht
  apply Sct.Stable.pull (H:=field w.f) (A:=inv M) (u:= -act (inv M) u)
  · rw [Perturb.coefficients_field,Perturb.coefficients_field];exact ha.inverse
  simpa [act_add,inv_act _ _ ha.nonsingular,add_assoc] using hv

structure Body (f : Coeff) : Prop where
  rotor : Rotor f
  positive : 0<det f 0
  focus : tr f 0^2<4*det f 0
  trace : 0<tr f 0
  frame : Frame f 0
namespace Body
variable (h : Body f)
include h
theorem simple : SimpleZeros f := by
  obtain ⟨w,M,u,hw,_,ha,_⟩ := h.frame
  exact simple_push ha hw.regular_roots
theorem inf : ¬badInfinity f := by
  obtain ⟨w,M,u,hw,_,ha,_⟩ := h.frame
  exact mt ha.inverse.infinity hw.chart.infty.1
theorem finite : (zeros f).Finite := Zeros.finite (leading_of_good_infinity h.inf) h.simple
theorem enc : Enclosed f 0 := h.frame.inside h.focus
theorem bound : Tests.Ceiling (field f) 0 := (h.frame.steady h.trace).2
theorem no_neutral (hp : Spoke.Pair f 0) : ¬neutral f := by
  have he := (h.frame.steady h.trace).1
  unfold Sct.Stable at he;rw [Perturb.coefficients_field] at he
  exact (he hp.forced).no_neutral h.enc
theorem counted (hp : Spoke.Pair f 0) : sizes f 0=(2,2) := by
  have he := h.no_neutral hp
  obtain ⟨I,J,hi,ha,hj,hb,hn⟩ := hp
  have hu : (field f).cycles=(field f).nest 0 := by
    ext G;exact ⟨fun hG=>⟨hG,(field_eval _ _).trans h.rotor.base,h.enc _ hG.1⟩,fun hG=>hG.1⟩
  have hv : {I,J}⊆(field f).cycles := pair_subset (Return.orbit_isolated he hi) (Return.orbit_isolated he hj)
  have hh := encard_mono hv
  rw [encard_pair hn,hu] at hh
  have ht := le_antisymm h.bound hh
  simp only [sizes,hu,ht]
theorem near : ∀ᶠ g in 𝓝 f, Frame g 0→vel g 0=0→Body g := by
  have hc : Continuous (fun g:Coeff=>tr g 0) := by unfold tr;fun_prop
  have hd : Continuous (fun g:Coeff=>det g 0) := by unfold det;fun_prop
  filter_upwards [h.rotor.near,hd.continuousAt.eventually_const_lt h.positive,
    (hc.pow 2).continuousAt.eventually_lt (continuous_const.mul hd).continuousAt h.focus,
    hc.continuousAt.eventually_const_lt h.trace] with g hr hd hf ht ha hz
  exact ⟨hr hz,hd,hf,ht,ha⟩
end Body
theorem body (h : w.Roots) (hu : 0<test w) (hf : Turns w) (ht : 0<tr w.f w.q) : Body (core w) :=
  ⟨core_rotor h hf,h.marked.2.1.2.trans_eq (track h).2.symm,by rw [(track h).1,(track h).2];exact hf,
   ht.trans_eq (track h).1.symm,⟨w,_,_,h,hu,move h,by rw [act_id,add_neg_cancel]⟩⟩
theorem body_near (h : w.Roots) (hu : 0<test w) (hf : Turns w) (ht : 0<tr w.f w.q) :
    ∀ᶠ g in 𝓝 (core w),Tests.Normal g→Body g := by
  filter_upwards [core_frame h hu,(body h hu hf ht).near] with g ha hb hc
  exact hb (ha hc) hc.zero
end Chambers.Skies.Median