import LagoonAccess261
import InletSurvey261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon
open Fence.Crowd (Only)
open Node.Elliptic (plus_push)
theorem face_thin (h : Face f) (hb : shallow f) (hn : Bridge.dual f≠0) (hs:Only f 0) (hz':vel f 0=0) (ht : tr f 0<0) :
    ¬neutral f ∧ Wheel.noPair f := by
  have hp := h.pushes
  rw [←Perturb.coefficients_field (Chart.process f),h.spec] at hp
  obtain ⟨hz,he⟩ := center hp hz'
  have hh := h.repels hn hb hz h.height (he.trans_lt ht)
  have hn : Tests.Narrow (field f) 0 := by
    apply Tests.Narrow.unpush hp;rw [act_zero,zero_add,Perturb.field_coefficients]
    exact hh.subsingle h.height
  have hg : Tests.Clean (field f) 0 := by
    apply Tests.Clean.unpush hp;rw [act_zero,zero_add,Perturb.field_coefficients]
    exact hh.clean
  have hn' := hg.no_neutral hs.around
  have hz := (field_eval _ _).trans hz'
  exact ⟨hn',fun _ hG _ hH => hn ⟨Return.orbit_isolated hn' hG.1,hz,hG.2⟩ ⟨Return.orbit_isolated hn' hH.1,hz,hH.2⟩⟩


def Detect (g:Coeff):=g 9=0 → g 5≠0 ∧ (g∈Hopf.plus → Bridge.dual g≠0 → ¬neutral g ∧ noPair g)

theorem Port.detect (h:Port g) (he:Face g) (hh:OpenShallow g):∀ᶠ u in 𝓝 (reverse g),Detect u:=by
  have hr:Tendsto reverse (𝓝 (reverse g)) (𝓝 g):=by
    simpa only [reverse_twice] using reverse_cont.tendsto (reverse g)
  filter_upwards [hr.eventually (he.near.and hh),hr.eventually h.uniform] with k he hu hk
  have hv:=he.1 (by simp [reverse,reflect,hk])
  have hw:k 5≠0:=by simpa [reverse,reflect] using hv.vertical
  refine ⟨hw,fun ht hk=>?_⟩
  have hz:=(Hold.reverse_base _).mpr ht.1
  obtain ⟨hn,hy⟩:=face_thin hv (he.2 hv) (by rwa [reverse_dual,neg_ne_zero]) (hu hz) hz
    (by rw [reverse_tr];exact neg_neg_of_pos ht.2)
  exact ⟨reverse_avoids hn,by simpa only [reverse_twice] using reverse_thin hy⟩

theorem Port.local_sink (h:Port f) (hh:∀ᶠ u in 𝓝 f,Detect u) (hn:f 9=0)
    (ht:0≤tr f 0) (hc:¬circuit f):Sct.localClass f:=by
  have hclear:=h.clear hc
  refine ⟨hclear.active h.rotor.base ht,?_⟩
  have he:∀ᶠ u in 𝓝 f,Bridge.Condition u:=by
    filter_upwards [hh,hclear] with k hv hh hn
    refine ⟨(hv hn).1,fun hp hk=>(regular_iff _).mpr ?_⟩
    obtain ⟨hu,hi,hc⟩:=hh hp
    have ho:=((hv hn).2 hp hk).1
    exact fun e=>e.elim hu fun e=>e.elim hi fun e=>e.elim ho hc
  obtain ⟨x,hx⟩:=hclear.horizontal h.rotor.base ht hn he
  obtain ⟨B,H,hH,hb⟩:=Bridge.align (show Pushes Id2 0 f f by simpa only [change_id] using change_spec Id2 0 f id_pos.ne') id_pos hn h.inf
  refine ⟨x,?_⟩
  filter_upwards [hb,hH.eventually hx] with y he hx hy hu
  obtain ⟨hd,hp,hk⟩:=he
  exact (hx hk (plus_push hy hp) (hp.regular.mpr hu)).trans (hp.joined hd hu).symm

theorem Port.thin_sink (h:Port f) (hh:∀ᶠ u in 𝓝 f,Detect u) (hn:f 9=0) (ht:0≤tr f 0):Thin f:=by
  have hv:Tendsto (bias f) (𝓝[>] (0:ℝ)) (𝓝 f):=by simpa only [one_mul] using bias_limit f 1
  filter_upwards [self_mem_nhdsWithin,hv.eventually (Zeros.simple_persists h.hl h.simple),hv.eventually (nearby h.hl h.simple h.positive),
    hv.eventually (good_infinity_persists h.inf),hv.eventually (eventually_eventually_nhds.mpr hh)]
    with t ht' hq hp hi he
  let g:=bias f t
  have hg:0<tr g 0:=by rw [show g=bias f t from rfl,bias_tr];exact add_pos_of_nonneg_of_pos ht (mul_pos two_pos ht')
  have hG:Tendsto (tilt g) (𝓝 0) (𝓝 g):=by simpa only [tilt_base] using (tilt_cont g).tendsto 0
  refine ⟨leading_of_good_infinity hi,hq,hp.2,?_⟩
  apply ((Bridge.dual_tilt (f:=g) hn hi (he.self_of_nhds hn).1).and_eventually (hG.eventually he)).mono
  rintro v ⟨hv,ha⟩
  exact ((ha hn).2 ⟨((h.rotor.biased t).tilted v).base,(tilt_trace _ _).symm ▸ hg⟩ hv).2
theorem Port.sink (h:Port f) (he:Face f) (hh:OpenShallow f) (ht:tr f 0≤0):Landing (reverse f):=by
  have hn:reverse f 9=0:=by simp [reverse,reflect,he.level]
  have ht:0≤tr (reverse f) 0:=by rw [reverse_tr];exact neg_nonneg.mpr ht
  have hd:=h.detect he hh
  exact ⟨h.flip,ht,fun hc _=>⟨h.flip.local_sink hd hn ht hc,fun _ _ _=>h.flip.thin_sink hd hn ht⟩⟩
end Lagoon

namespace Sheet.Valid
variable {a:Sheet} (h:a.Valid)
include h
theorem shallow (hu:0<a.u) (t:ℝ):OpenShallow (a.F t):=by
  apply (h.range t).damping
  rw [a.pr]
  change 0<a.P-a.B
  unfold P B
  linarith only [mul_pos h.1.1 (show 0<1+a.u+a.v+a.w by linarith only [hu,h.sorted.1,h.sorted.2.1])]
end Sheet.Valid
end Chambers.Sct.Inlet
