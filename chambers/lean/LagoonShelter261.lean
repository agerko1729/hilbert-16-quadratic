import LagoonSunset261
import HoldEarly261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon
open Node.Elliptic (Protected)
theorem Thin.safe (hh:Thin f) (h:Port f) (ht:tr f 0=0) (hp:Protected f):¬circuit f:=by
  intro hc
  obtain ⟨K,hK,hsep⟩:=h.rim hc
  obtain ⟨B,hB,hz,hg⟩:=hp
  have ha {p} (hp:p∈Lift.up '' B) (he:p∈Limit.fixed f):0<p.2 ∧ affine p=0:=by
    obtain ⟨q,hq,rfl⟩:=hp
    have hh:=Wheel.up_pos q
    have h₁:=(finite_zero hh.ne' he.2).2
    rw [Lift.affine_up] at h₁ ⊢
    exact ⟨hh,hz _ hq h₁⟩
  have h₁ : ∀ p∈Lift.up '' B, p∈Limit.fixed f → Angle.focus f p := by
    intro p hp he
    obtain ⟨hw,hq⟩:=ha hp he
    exact ⟨he,hw,by rw [hq,ht];linarith only [h.positive]⟩
  let S:=affine ⁻¹' Wheel.inner K
  have ho:=inner_open hK.finiteSize.isClosed
  have h₂ : ∀ p∈Lift.up '' B, p∈Limit.fixed f → S∈𝓝 p := by
    intro p hp he
    obtain ⟨hw,hq⟩:=ha hp he
    exact (Ridge.affine_cont hw).preimage_mem_nhds (ho.mem_nhds (hq.symm ▸ hK.origin))
  have h₃ : ∀ z T,ClosedOrbit f z T → ∀ t,S∈𝓝 (z t):=by
    intro z T hz t
    have he:=hK.enclosed hsep h.positive hz.projects (h.only.around _ hz.projects)
    exact (Ridge.affine_cont (hz.interior t)).preimage_mem_nhds (ho.mem_nhds (he (mem_range_self t)))
  have hb:=Limit.focus_capture (Limit.simple_finite_fixed h.simple h.inf) (hB.image Lift.continuous_up).isClosed h₁ h₂ h₃
  apply hh.conflict h ht.ge ⟨fun _ => (wedge_fixed _).ge,fun _ h => h⟩ hK
  filter_upwards [(bias_limit f 2).eventually ((hg.and hb).and (h.uniform.and (nearby h.hl h.simple h.positive))),
    self_mem_nhdsWithin] with d hh hd
  have hr:=h.rotor.biased (2*d)
  have hv:0<tr (bias f (2*d)) 0:=by rw [bias_tr,ht];linarith only [show 0<d from hd]
  obtain ⟨G,hG,hs⟩:=hh.1.1 ⟨hr.base,hv⟩
  obtain ⟨z,T,hz,he⟩:=Lift.of_periodic hG
  have hk:=hh.1.2 z T hz (he.subset.trans (image_mono hs))
  have hm:G⊆inner K:=by rw [←lift_eq he];rintro _ ⟨s,rfl⟩;exact hk (mem_range_self s)
  have ho:=periodic_guard hr hh.2.2.2 hG ((hh.2.1 hr.base).around _ hG)
  have hw:=RegularRim.of_orbit hG
  obtain ⟨r,_,hq⟩:=ho.point (show ((1,0):Plane)≠0 by simp)
  exact ⟨G,ho,hw,_,hq.1,hm hq.1,(ho.moving hq).resolve_right (hw _ hq)⟩
theorem Port.held (h:Port f) (hp:Protected f):Held f:=by
  obtain ⟨B,hB,hz,hg⟩:=hp
  refine ⟨B,hB,hz,?_⟩
  filter_upwards [hg,h.uniform] with k hk hu hp
  obtain ⟨G,hG,hs⟩:=hk hp
  exact ⟨G,hG,hs,(hu hp.1).around _ hG⟩
end Lagoon
namespace Sheet
variable {a:Sheet} {r i:ℝ}
theorem Valid.secure (h:a.Valid) (hi:0<a.u) (hh:Held a.ash):a.ashore:=
  h.ashore hi ((h.thinner hi).safe (h.harbor hi).flip a.ash_mark hh.pressed.1)
theorem Site.secure (h:a.Site r i) (he:Cut.shelter (a.arm r).model):a.ashore:=by
  have hp:=h.harbor
  have hk:=hp.flip.held (he hp.inf hp.simple).1
  have ha:=reverse_push h.push
  have hu (g:Coeff):reverse (a.ω • g)=a.ω • reverse g:=by
    ext j;fin_cases j<;>simp [reverse,reflect]
  rw [hu] at ha
  exact h.good.secure h.pos.1 ((hk.scale h.good.frequency).push ha)
theorem bears.near (h:a.bears f):∀ᶠ b in 𝓝 a,b.bears f:=
  (camp.tendsto _).eventually (Node.Elliptic.Related.near h)
theorem bears.limit (h:a.ashore) (hf:∃ᶠ b:Sheet in 𝓝 a,b.ashore ∧ b.bears f):a.bears f:=by
  obtain ⟨g,hg⟩:=h.2
  obtain ⟨_,⟨hv,h₁⟩,h₂⟩:=(hf.and_eventually (bears.near hg)).exists
  exact hg.prepend (h₁.join h₂ hv)
theorem bears.dark (hf:a.bears f) (ho:(field f).cycles.encard=1):¬a.clear:=by
  intro ha
  have hj:=ha.2.2.1
  have hn:=ha.1.attracts ha.2.2.2
  have hp:Lagoon.Port a.ash:=(ha.1.harbor ha.2.1.1).flip
  have he:=hj.near (Hopf.cubic hj.zero hj.trace hj.positive hn.ne)
  have hv:Tendsto (fun g:Coeff=>(reverse g,(0:Plane))) (𝓝 a.ash) (𝓝 (a.F 0,0)):=by
    have hx:reverse a.ash=a.F 0:=reverse_twice _
    exact (hx ▸ reverse_cont.tendsto a.ash).prodMk_nhds tendsto_const_nhds
  obtain ⟨g,hg,hh,hu,hc⟩:=((Hopf.plus_frequent hp.rotor.base a.ash_mark).and_eventually
    ((hv.eventually he).and (hp.uniform.and hf))).exists
  have hz:vel (reverse g) 0=0:=by
    have hw:=hg.1
    simp [vel,hom,reverse,reflect] at hw ⊢;exact hw
  have ht:tr (reverse g) 0<0:=by rw [reverse_tr];exact neg_neg_of_pos hg.2
  obtain ⟨hr,he⟩:=(hh hz).1 (mul_pos_of_neg_of_neg ht hn)
  have hok:=Lagoon.one_at (hc hg ((reverse_good g).mp hr)) (hu hg.1) hg.1 ho
  rw [←reverse_sizes g] at hok
  have hk:(field (reverse g)).nest 0=∅:=eq_empty_iff_forall_notMem.mpr fun _ ha=>by
    have hu:=ha.1;rw [he] at hu;exact hu
  change ((field (reverse g)).nest 0).encard=1 at hok
  simp [hk] at hok
end Sheet
end Chambers.Sct.Inlet
