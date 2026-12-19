import LagunaChannel261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Laguna.Top
open Node.Elliptic (Trap)
open Lagoon (Uniform Port)
open Fence.Crowd (Only)
variable (h:Top f)
include h
theorem strong_uniform (ht:0<tr f 0) (hb:∀ᶠ g in 𝓝 f,g∈Hopf.plus → Tests.Forced g 0):Uniform f:=by
  obtain ⟨B,H,hH,hk⟩:=Bridge.align (show Pushes Id2 0 f f by simpa only [change_id] using change_spec Id2 0 f id_pos.ne') id_pos h.level h.toFace.sector.infty.1
  have hc:Continuous (fun g:Coeff=>tr g 0):=by unfold tr;fun_prop
  filter_upwards [hk,hH.eventually h.nearby,hH.eventually hb,hH.eventually (hc.continuousAt.eventually_const_lt ht)] with k hk hh hb ht he
  have hh:=hh hk.2.2
  have ha:=hk.2.1.forward 0
  simp only [act_zero,zero_add,he] at ha
  apply Only.pull hk.2.1
  simpa only [act_zero,zero_add] using (hh.large ha ht (hb ⟨ha,ht⟩)).2
theorem ample (hr:Rotor f) (ht:tr f 0=0) (hb:∀ᶠ g in 𝓝 f,g∈Hopf.plus → Tests.Forced g 0):theta f≤beta f:=by
  by_contra! he
  have hc:=h.continuity.1.eventually_lt h.continuity.2.1 he
  have hu:∀ᶠ t in 𝓝[>] (0:ℝ),False:=by
    filter_upwards [self_mem_nhdsWithin,(bias_limit f 2).eventually (h.nearby.and (hb.and hc))] with t ht' hk
    have hp:bias f (2*t)∈Hopf.plus:=⟨(hr.biased _).base,by rw [bias_tr,ht,zero_add];exact mul_pos two_pos (mul_pos two_pos ht')⟩
    have hh:=hk.1 (show bias f (2*t) 9=0 by simpa [bias] using h.level)
    exact (hh.large hp.1 hp.2 (hk.2.1 hp)).1.not_ge hk.2.2.le
  exact hu.exists.choose_spec
theorem occupied (hr:Rotor f) (hs:SimpleZeros f) (ht:0≤tr f 0) (hp:Trap f):Port f:=by
  have hi:=h.toFace.sector.infty
  have hd:0<det f 0:=by linarith only [sq_nonneg (tr f 0),h.focus]
  have hb:=hp.birth hr (leading_of_good_infinity hi.1) hs hd
  refine ⟨hr,hd,hs,hi.1,hi.2.2,?_⟩
  rcases ht.eq_or_lt with ht|ht
  · have hv:=h.weak hr.base ht.symm
    exact h.uniform_margin (hv.2.trans_le (h.ample hr ht.symm hb)) hv.1
  exact h.strong_uniform ht hb
end Laguna.Top
namespace Sheet.Valid
open Node.Elliptic (Trap)
variable {a:Sheet} (h:a.Valid)
include h
theorem top (hs:a.Split) (ht:0≤t) (hk:t^2<4*a.Δ):Laguna.Top (a.F t):=by
  refine ⟨h.range t,?_,?_⟩
  · rw [a.pr];exact add_pos_of_pos_of_nonneg ((show a.Stair from ⟨h.2.1,hs⟩).b h.1.1.le) ht
  rwa [(a.mark t).2.1,(a.mark t).2.2]
theorem split_weak (hs:a.Split) (hp:Trap (a.F 0)):Lagoon.Port (a.F 0):=
  (h.top hs le_rfl (by linarith only [h.pos])).occupied h.weak (h.simple _) (a.mark _).2.1.ge hp
theorem split_source (hs:a.Split) (ht:0≤t) (hp:t^2<4*a.Δ)
    (hj:JoinedIn U f (a.F t)) (hm:(sizes (a.F t) 0).2≠0) (ho:(field f).cycles.encard=1):
    Node.Elliptic.Related f (a.F 0) ∧ Lagoon.Moored (a.F 0):=by
  have hr:=h.rotor hp
  have hh:=Sct.trapped (regular_forced hj.target_mem hr.base hm) hr (h.hp t)
  apply h.sail ht _ hj ho
  intro s hu
  have hv:=(pow_le_pow_left₀ hu.1 hu.2 2).trans_lt hp
  have hg:=Lagoon.advance (sub_nonneg.mpr hu.2) (a.shift s t)
  have hk:=hh.motion hr (h.hl _) (h.simple _) (h.hp _) (ht.trans_eq (a.mark _).2.1.symm) (h.rotor hv) hg
  exact (h.top hs hu.1 hv).occupied (h.rotor hv) (h.simple _) (hu.1.trans_eq (a.mark _).2.1.symm) hk
end Sheet.Valid
end Chambers.Sct.Inlet
