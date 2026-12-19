import SkiesEchoRay261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast
open Chambers.Affine Wheel Trine
open FourCycles (rayReturn launch)
variable {w:Data} {m:Plane} {s t:ℝ}
theorem near_detune (h:w.Roots) (ht:Weak w) (he:ell w≠0) {a:ℝ} (ha:0<a):
    ∀ᶠt in 𝓝 (0:ℝ),t*ell w<0→∃G∈(field (atRate w t).f).nest w.q,G⊆Metric.ball w.q a:=by
  obtain ⟨u,hu,hf⟩:=first_mul h ht
  have hp:Hopf.first w.f w.q≠0:=by rw [hf];exact mul_ne_zero hu.ne' he
  obtain ⟨R,hR,hh⟩:=Hopf.cubic h.zn.2.1 ht h.marked.2.1.2 hp
  filter_upwards [((weak_limit h ht).prodMk_nhds tendsto_const_nhds).eventually (hh _ ha)] with t hh hk
  have hv:tr (atRate w t).f w.q*Hopf.first w.f w.q<0:=by
    apply neg_of_mul_neg_right _ h.hC.le
    rw [←mul_assoc,at_rate h,hf,mul_left_comm]
    exact mul_neg_of_pos_of_neg hu hk
  obtain ⟨G,hG,hr,_⟩:=(hh (at_roots h t).zn.2.1).2 hv
  exact ⟨G,hG.1,hr⟩
theorem clear_of_few (h:w.Roots) (ht:Weak w) (hu:test w<0)
    (hs:∃ᶠ t in 𝓝 (0:ℝ),t*ell w<0 ∧ Few (atRate w t).f w.q):Hopf.Clean w.f w.q:=by
  obtain ⟨t,hv,hg⟩:=hs.exists
  have hn:=right_ne_zero_of_mul hv.ne
  refine void_clean h ht ?_ (unknotted h ht hu (left_ne_zero_of_mul hv.ne) hg)
  intro G hG
  obtain ⟨x,hx⟩:=(show Wake w from ⟨G,hG,wraps h (weak_turn h ht) G hG,h.zn.2.1⟩).ray h
  obtain ⟨u,hp,he⟩:=first_mul h ht
  have hd:Hopf.first w.f w.q≠0:=by rw [he];exact mul_ne_zero hp.ne' hn
  obtain ⟨a,ha,hh⟩:=((show ∀ᶠa in 𝓝[>] (0:ℝ),a∈Ioo 0 x from Ioo_mem_nhdsGT hx.1.pos).and
    (side_gap h.zn.2.1 (Hopf.zeroTrace ht h.marked.2.1.2) hd)).exists
  rw [he,mul_left_comm,h.spec] at hh
  have hh:=earlier hx (mark_ray h) (level_ray h) ha.1 ha.2 (pos_of_mul_pos_right hh hp.le)
  obtain ⟨t,⟨hk,hf⟩,hr,hh⟩:=(hs.and_eventually ((near_detune h ht hn ha.1).and hh)).exists
  obtain ⟨G,hG,hr⟩:=hr hk
  obtain ⟨y,hy,hh⟩:=hh hk
  have hz:rate w=0:=by rw [rate,←h.tq,ht,mul_zero]
  rw [←rt_tip h t,hz,zero_add] at hh
  have hv:=at_roots h t
  obtain ⟨K,hK,hS,hP⟩:=hh.realize (mark_ray hv) (level_ray h)
  rw [←hv.spec] at hP
  have hp:K∈(field (atRate w t).f).nest w.q:=⟨Return.orbit_isolated hf.1 hP.1,(field_eval _ _).trans hv.zn.2.1,hS⟩
  have he:G=K:=encard_le_one_iff_subsingleton.mp hf.2.le hG hp
  rw [he] at hr
  have hh:=hr (show launch w.q y∈K∩FourCycles.markRay w.q from hK.symm ▸ mem_singleton _).1
  rw [Metric.mem_ball,FourCycles.Confinement.launch_dist,abs_of_pos (ha.1.trans hy.1)] at hh
  exact hy.1.not_gt hh
theorem positive_clean (h:w.Roots) (ht:Weak w) (hu:test w<0) (he:0<ell w) (hm:0<w.m):
    Hopf.Clean w.f w.q:=by
  apply clear_of_few h ht hu
  have hf:Continuous (fun t=>(atRate w t).m):=by unfold atRate Data.skew Data.m Data.N;fun_prop
  have hz:0<(atRate w 0).m:=by rwa [weak_zero h ht]
  refine ((detunes _ he.ne').and_eventually ((near_detune h ht he.ne' zero_lt_one).and
    (hf.continuousAt.eventually_const_lt hz))).mono ?_
  rintro t ⟨ht,hs,hg⟩
  have hp:=at_roots h t
  have hh:=sink hp (at_neg h (neg_of_mul_neg_left ht he.le)) hg
  obtain ⟨G,hG,_⟩:=hs ht
  have hn:Turns (atRate w t):=by
    have ha:Binest.Circle (atRate w t).f (atRate w t).q G:=⟨hG.1.1,hG.2.2,hp.zn.2.1⟩
    simpa only [Turns,Node.Focus,trace_jac,determinant_jac] using ha.focus
  exact ⟨ht,few_of hp ⟨G,hG⟩ one_ne_zero (fun G P x hP=>mul_pos zero_lt_one (sub_pos.mpr (hh _ (wraps hp hn _ hP.1) _ _ hP)))⟩
end Chambers.Skies.Median.Coast